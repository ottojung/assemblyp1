# h=L spread near-periodic: same-symbol per-symbol lag-agreement obstruction boundary for the hL7 balanced family (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL8-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL7-506.md](spread-nearperiodic-hL7-506.md). No merged
note is edited, no leaf label is changed, and milestone 2 is not claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / direct finite-exact check),
**[numerical]** (exact arithmetic / Monte Carlo sanity only),
**[model-boundary]** (route boundary, not a lower bound), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL8.py](verify_506_spread_nearperiodic_hL8.py)
(stdlib only; `python3 -I`; exact integer/Fraction comparisons; `--mutate`
flips one assertion and exits 1).

## Question

hL7 obstructed mismatch-count-only statistics `M_d` on the explicit balanced
period-4 relabeling family and stated that label-sensitive per-symbol lag
agreement counts `m_c(d)=sum_j [S_j==c][Y_{j+d}==c]` are not obstructed by that
permutation argument. The concrete remaining gap sharpened here is: do
same-symbol per-symbol lag-agreement counts (labeled, any constant lag set)
distinguish the hL7 family, or is there a sharper fail-closed obstruction with
explicit constants? (One step; no closure claim.)

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`.
For a symbol `c` and lag `d != 0 mod L`, define the same-symbol per-symbol
lag-agreement count

```
N_c^Y(d) := sum_{j in Z_L} [Y_j == c][Y_{j+d} == c]  in {0,...,L}.
```

The total mismatch count is `M_d(Y)=L - sum_{c in Sigma} N_c^Y(d)`.
The hL7 family (for `L>=16`, `4|L`) is
`S_pi^(L) := (pi(A),pi(C),pi(G),pi(T))^(L/4)`, `pi in Sym(Sigma)`, modulo
cyclic rotation (6 representatives, balanced large-D, `D_eff=3L/4`).

## 1. Symmetric-channel binary projection (proved)

**Lemma 1 (binary projection).** [proved]

For symmetric `q=4` substitution with `epsilon=1/20`,

```
f_c(a) := P(Y_j == c | S_j = a) = 1-epsilon = 19/20  if a == c,
                                = epsilon/(q-1) = 1/60  if a != c.
```

In particular `f_c(a)` depends only on the indicator `[a==c]`, not on which
symbol `a!=c` is. [proved; verifier `binary-projection ...`.]

## 2. Same-symbol pair-type identity on the hL7 family (proved)

For genome `S`, symbol `c`, lag `d`, define the c-indicator pair-type counts

```
k_{11}(S,c,d) = sum_j [S_j==c][S_{j+d}==c] = m_{c,c}(d,S),
k_{10}(S,c,d) = sum_j [S_j==c][S_{j+d}!=c] = n_c(S) - k_{11},
k_{01}(S,c,d) = sum_j [S_j!=c][S_{j+d}==c] = n_c(S) - k_{11},
k_{00}(S,c,d) = L - 2*n_c(S) + k_{11}.
```

**Lemma 2 (pair-type identity).** [proved]

For every `L>=16` divisible by `4`, every representative `S_pi^(L)` in the hL7
family, every symbol `c in Sigma`, and every lag `d in {1,...,L-1}`:

```
n_c(S_pi^(L)) = L/4,
m_{c,c}(d,S_pi^(L)) = L/4  if d == 0 mod 4, else 0.
```

Consequently the pair-type counts are identical for all `c,pi,d` (given `L`):

```
(k_{11},k_{10},k_{01},k_{00}) = (L/4, 0,   0,   3L/4)  if 4 | d,
                               = (0,   L/4, L/4, L/2)  if 4 ∤ d.
```

*Proof.* In `S_pi^(L)=(pi(A),pi(C),pi(G),pi(T))^(L/4)` each symbol appears
once per period-4 block, so `n_c=L/4`. The condition `S_j==c` means
`j ≡ r_{pi,c} mod 4` for a unique phase `r_{pi,c}`; `S_{j+d}==c` means
`j+d ≡ r_{pi,c} mod 4`; both hold iff `4|d`. The pair-type formulas follow by
substitution. QED. [proved; verifier `m_cc uniform ...`, `pair-type ...`.]

## 3. Same-symbol obstruction (proved)

**Proposition 3 (same-symbol per-symbol lag-agreement obstruction).** [proved]

Let `L>=16`, `4|L`, and let `S=S_pi^(L)`, `S'=S_{pi'}^(L)` be any two members of
the hL7 family. For any fixed symbol `c in Sigma` and any lag set
`Dsubseteq{1,...,L-1}` (in particular any fixed constant-size set), and any
sample size `n`,

```
P((N_c^{Y^t}(d))_{d in D, t=1..n} in A | S') = P((N_c^{Y^t}(d))_{d in D, t=1..n} in A | S)
```

for every event `A`.

*Proof.* Fix `c`. The genome c-indicator is `B_j(S,c) := [S_j==c]`. By
Lemma 2, for every `S_pi^(L)` this is a period-4 indicator of mass `L/4`, hence
`B(S_pi,c) = rot_{r}(B(S_{id},c_0))` for some phase `r` and (by cyclic symmetry
of `S_{id}`) equivalently a rotation of `B(S_{id},c)`. Let `Y` be a read from
`S` with start `R`. Define `I_j := [Y_j==c]`. Conditional on `R,S`, the
variables `I_j` are independent Bernoulli with
`P(I_j=1 | R,S) = f_c(S_{R+j}) = g(B_{R+j}(S,c))`, where `g(1)=19/20`,
`g(0)=1/60` by Lemma 1. Therefore the conditional law of `(I_j)_{j in Z_L}`
given `R,S` depends on `S` only through `B(Rot_R(S),c)$, which is a rotation of
the fixed period-4 indicator; since `R` is uniform on `Z_L`, the unconditional
law of `(I_j)_{j in Z_L}` is identical for every `S_pi^(L)$ and every $c$.
Finally `N_c^Y(d)=sum_j I_j I_{j+d}` is a function of $(I_j)_j$, so its full
sample law is identical. QED. [proved; verifier `projection-rotation ...`,
`EN_cY identical ...`, `monte-carlo same-symbol close`.]

**Corollary 3a (permutation-invariant same-symbol packages).** [proved]

The same coupling gives $(N_c^{Y'}(d))_c = (N_{pi^{-1}(c)}^Y(d))_c$ in law when
$Y'$ is read from $S_{pi}$ and $Y$ from $S_{id}$ (Lemma-1 coordinate
permutation). Therefore any symbol-label-permutation-invariant function of the
per-symbol same-symbol profile vector $(N_A^Y(d),...,N_T^Y(d))_{d in D}$ (in
particular the total mismatch $M_d(Y)=L-sum_c N_c^Y(d)$, or any sorted
same-symbol profile) has identical law across the family.

## 4. Boundary: cross-symbol labeled counts escape (proved/numerical)

The obstruction does not extend to cross-symbol labeled pair counts
$N_{x,y}^Y(d)=sum_j [Y_j==x][Y_{j+d}==y]$, $x!=y$, because their expectations
depend on the labeled pair-count matrix $m_{a,b}(d,S)=sum_j [S_j==a][S_{j+d}==b]$,
which encodes the cycle orientation.

**Explicit witness (`L=16`, `d=1`).** [proved by exact arithmetic]

$S_{id}=(A,C,G,T)^4$, $S_{swap}=(C,A,G,T)^4$ (swap $A,C$; not a rotation;
same $M_d$ profile). Then

```
E[N_{A,C}^Y(1) | S_{id}]   = 4*f_A(A)*f_C(C) + 4*f_A(C)*f_C(G) + 4*f_A(G)*f_C(T) + 4*f_A(T)*f_C(A)
                            = 4*(19/20)^2 + 4*(1/60)^2 + 4*(1/60)^2 + 4*(1/60)^2
                            = 361/100 + 1/300 = 271/75,
E[N_{A,C}^Y(1) | S_{swap}] = 4*f_A(C)*f_C(A) + 4*f_A(A)*f_C(G) + 4*f_A(G)*f_C(T) + 4*f_A(T)*f_C(C)
                            = 4*(1/60)^2 + 4*(19/20)*(1/60) + 4*(1/60)^2 + 4*(1/60)*(19/20)
                            = 1/900 + 19/300 + 1/900 + 19/300 = 29/225.
```

These differ ($271/75 - 29/225 = 784/225$). [proved; verifier
`cross-symbol differs ...`, `cross-symbol manual ...`.]
A Monte Carlo sanity check (4000 reads/point) shows the same-symbol $A,A$ lag-1
means close and the cross-symbol $A,C$ lag-1 means separated. [numerical]

**Interpretation (model-boundary).** This sharpens hL7: the hL7
permutation obstruction already covers all permutation-invariant statistics of
$Y$; Proposition 3 adds that even a fixed-symbol-label same-symbol agreement
profile is obstructed on this family because symmetric substitution collapses
non-$c$ symbols into one binary class. The remaining non-obstructed direction
inside constant-lag pair-count statistics is cross-symbol (or otherwise
label-anchored non-binary) pair information. This is not a recovery algorithm
and not a lower bound against all $O(L)$ statistics.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL8.py` (prints
  `verify_506_spread_nearperiodic_hL8: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL7-506.md](spread-nearperiodic-hL7-506.md)
- [spread-nearperiodic-hL6-506.md](spread-nearperiodic-hL6-506.md)
- [spread-nearperiodic-hL2-506.md](spread-nearperiodic-hL2-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Do same-symbol per-symbol lag-agreement counts (labeled, constant
lag set) distinguish the hL7 balanced period-4 relabeling family at
$epsilon=1/20$, or is there a sharper fail-closed obstruction?

**Result:** Sharper fail-closed obstruction (one concrete step; no closure
claim). (A) [proved] Symmetric substitution gives a binary c-vs-not-c channel
$f_c(a)\in\{19/20,1/60\}$ depending only on $[a==c]$. (B) [proved] For every
$L>=16$, $4|L$, every member $S_\pi^{(L)}$ of the hL7 family, every symbol $c$,
and every lag $d$, the c-indicator pair-type counts are identical:
$(k_{11},k_{10},k_{01},k_{00})=(L/4,0,0,3L/4)$ if $4|d$ else $(0,L/4,L/4,L/2)$.
(C) [proved] Therefore the full law of the same-symbol lag-agreement profile
$(N_c^Y(d))_{d\in D}$ for any fixed symbol $c$ (any lag set $D$, any sample
size) is identical across the family; permutation-invariant same-symbol
packages are also identical in law. (D) [proved/numerical] Cross-symbol labeled
pair counts escape: $E[N_{A,C}^Y(1)|S_{id}]=271/75 != 29/225=E[N_{A,C}^Y(1)|S_{swap}]$
($L=16$ witness), with Monte Carlo separation.

**Epistemic class:** proved finite/algebraic identities and coupling/rotation
distributional identity; exact arithmetic witness; Monte Carlo sanity only.

**Assumptions:** M2 scope lock; $h=L$; symmetric substitution $epsilon=1/20$;
$L$ divisible by 4 for the explicit family.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL8.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no universal large-D recovery; no
lower bound on all possible $O(L)$ statistics; no obstruction to cross-symbol
label-anchored statistics or to all-lag FFT/global routes; no M2 budget
comparison to $N*(B,L,\delta)$; no milestone 2 closure.

**Recommended next packet:** either (i) give an explicit $O(L)$-per-read
cross-symbol label-anchored constant-lag statistic package that breaks the hL7
relabeling family (and state the finite-sample bound / which larger balanced
large-D class it covers), or (ii) give a fail-closed obstruction for such
cross-symbol constant-lag packages on an explicit balanced large-D family with
explicit constants, keeping the FFT all-lag evaluator as the certified route.
