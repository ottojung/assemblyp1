# h=L spread near-periodic: mismatch-profile permutation obstruction for balanced large-D (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL7-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL5-506.md](spread-nearperiodic-hL5-506.md) (histogram-only
large-D obstruction) and
[spread-nearperiodic-hL6-506.md](spread-nearperiodic-hL6-506.md) (fixed-lag
`M_1` witness-family certificate and single-lag non-universality). No merged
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
[verify_506_spread_nearperiodic_hL7.py](verify_506_spread_nearperiodic_hL7.py)
(stdlib only; `python3 -I`; exact integer/Fraction comparisons; `--mutate`
flips one assertion and exits 1).

## Question

hL6 recommendation (ii) asked for a fail-closed obstruction showing an explicit
balanced large-D family not distinguishable by any fixed constant number of lag
mismatch counts at `epsilon=1/20` (with explicit constants), while keeping the
FFT all-lag evaluator as the certified route. This note gives that obstruction
in a stronger form: a full-lag mismatch-profile law identity.

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`.
`D_eff(S)=L-max_a n_a(S)`; large-D balanced family means `D_eff(S)=3L/4`
(histogram `(L/4,L/4,L/4,L/4)`).

For lag `d != 0 mod L`, the cyclic mismatch count is

```
M_d(S) := sum_{j in Z_L} [S_j != S_{j+d}]  in {0,...,L}.
```

Imported from hL6 (not re-derived): for two positions,
`p_same=29/300`, `p_diff=871/900`, `gap=196/225`, and
`E[M_d(Y) | S] = (L-M_d(S))*p_same + M_d(S)*p_diff`. [proved in hL6; verifier
`noise ...` and `expectation identical ...`.]

## 1. Permutation invariance of the mismatch profile (proved)

**Lemma 1 (mismatch-profile permutation invariance).** [proved]

Let `pi : Sigma -> Sigma` be any symbol bijection and let `S' := pi(S)`
(componentwise, `(pi(S))_j = pi(S_j)`).

1. For every lag `d`, `M_d(S') = M_d(S)`.
2. For every read string `y in Sigma^L`, `M_d(pi(y)) = M_d(y)` for every `d`.
3. The symmetric substitution channel is permutation-invariant:
   `P_channel(pi(b) | pi(a)) = P_channel(b | a)` for all `a,b`.
4. Consequently the noisy mismatch-profile observation law is identical:
   for every lag set `Dsubseteq{1,...,L-1}` and every event `A`,

```
P((M_d(Y))_{d in D} in A | S') = P((M_d(Y))_{d in D} in A | S).
```

*Proof.* (1),(2) hold because `pi` is a bijection, so `pi(u)!=pi(v)` iff
`u!=v`. (3) holds for symmetric substitution: diagonal entries are `1-epsilon`
and off-diagonal entries are `epsilon/(q-1)`, so conjugation by a permutation
preserves the matrix. (4) Couple a read from `S` as `(R,Y)` with `R` uniform on
`Z_L` and `Y_j ~ P_channel(.|S_{R+j})` iid given `R,S`, and define
`Y' := pi(Y)`. By (3) and independence,
`P(Y'=y' | R,S') = prod_j P_channel(pi^{-1}(y'_j) | S_{R+j}) = P(Y=pi^{-1}(y') | R,S)`.
By (2), `M_d(Y')=M_d(Y)` for all `d`. Marginalizing uniform `R` gives
`P((M_d(Y'))_{d in D} in A | S') = P((M_d(Y))_{d in D} in A | S)`. QED.
[proved; verifier `perm-invariance ...` / `read-perm-invariance ...` for (1),(2)
on deterministic/random instances, and `expectation identical ...` /
`full expectation vector identical` for the hL6 expectation corollary.]

**Corollary 1a (expectation identity).** [proved]
For every `d`, `E[M_d(Y)|S'] = E[M_d(Y)|S]` (immediate from Lemma 1(1) and the
hL6 expectation formula).

## 2. Explicit balanced large-D obstruction family (proved)

Assume `L >= 16` and `4 | L` (so the period-4 balanced family is defined and
`D_eff=3L/4 > tau_*(L)` in the named small-defect regime).

For a permutation `pi` of `Sigma`, define the period-4 balanced genome

```
S_pi^(L) := (pi(A), pi(C), pi(G), pi(T))^(L/4).
```

Let `F_L := {S_pi^(L) : pi in Sym(Sigma)}` modulo cyclic rotation.

**Proposition 2 (mismatch-profile fail-closed obstruction).** [proved]

For every `L >= 16` divisible by `4`:

1. `|F_L / rotation| = 6` (the 24 symbol permutations split into 6 cyclic-shift
   classes of size 4).
2. Every representative is balanced large-D: histogram `(L/4,L/4,L/4,L/4)` and
   `D_eff = 3L/4`.
3. Distinct representatives are not cyclic rotations.
4. All representatives share the same full mismatch profile

```
M_d(S_pi^(L)) = L   if d != 0 mod 4,
M_d(S_pi^(L)) = 0   if d == 0 mod 4,
                for every d in {1,...,L-1}.
```

5. (Fail-closed obstruction, strong form.) For any two distinct representatives
   `S, S' in F_L / rotation`, any lag set `Dsubseteq{1,...,L-1}` (in particular
   any fixed constant-size set), and any sample size `n`, the joint law of the
   mismatch-count observations `((M_d(Y^t))_{d in D})_{t=1..n}` is identical
   under `S` and under `S'`. Therefore no decision rule based only on lag
   mismatch counts can distinguish `S` from `S'` at any sample size.

*Proof.* (1) A cyclic rotation by `r` maps the period-4 word to the word induced
by the cyclically shifted symbol permutation; conversely equality up to rotation
is exactly cyclic shift of the 4-tuple. (2) is direct counting. (3) is direct
finite verification of the 6 representatives. (4) in a period-4 word over four
distinct symbols, position `j+d` has the same symbol as `j` iff `4|d`, else a
different one; this is invariant under relabeling by (1) of Lemma 1. (5) is
Lemma 1(4) applied to each iid read and then to the product sample. QED.
[proved; verifier `family size ...`, `balanced ...`, `D_eff ...`,
`not-rotation ...`, `same-profile ...`, `profile-formula ...`,
`M1 equal/value ...`.]

## 3. Explicit witnesses and boundary

**Witnesses (`L=16`).** [proved]
`S1=(A,C,G,T)^4`, `S1'=(A,G,T,C)^4`, and the other four rotation-class
representatives all have histogram `(4,4,4,4)`, `D_eff=12`, and identical full
profile `(16,16,16,0,16,16,16,0,16,16,16,0,16,16,16)`. The pair `S1,S1'` is not
a cyclic rotation.

**Boundary against hL6.** [proved]
hL6 distinguishes the balanced family `S1=(A,C,G,T)^4`, `S2=(A,A,C,C,G,G,T,T)^2`,
`S3=A^4C^4G^4T^4` by `M_1` (`M_1=16,8,4` respectively), because those genomes
have different mismatch profiles. The obstruction family here lies on the same
`M_1=16` (indeed same full-profile) fibre as `S1` but contains non-rotation
genomes that `M_1` and every other lag mismatch count cannot distinguish.

**What this does not obstruct.** [model-boundary / open]
The obstruction applies to mismatch-count-only statistics `M_d` (and any
function of them). It does not obstruct label-sensitive per-symbol lag
agreement counts `m_c(d)=sum_j [S_j==c][Y_{j+d}==c]` or the hL2/Lemma-2 FFT
identity `m(d)=sum_c sum_j [S_j==c][Y_{j+d}==c]`: permuting genome labels
permutes the symbol channels and is visible through labeled counts. The
`O(L log L)` FFT all-lag evaluator remains the certified computation route
(hL2/hL4). Whether any `O(L)`-per-read label-sensitive placement-free statistic
package suffices for a larger balanced large-D class remains open.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL7.py` (prints
  `verify_506_spread_nearperiodic_hL7: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-hL5-506.md](spread-nearperiodic-hL5-506.md)
- [spread-nearperiodic-hL6-506.md](spread-nearperiodic-hL6-506.md)
- [spread-nearperiodic-hL2-506.md](spread-nearperiodic-hL2-506.md)
- [spread-nearperiodic-hL4-506.md](spread-nearperiodic-hL4-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Is there an explicit balanced large-D family that is not
distinguishable by any fixed constant number of lag mismatch counts at
`epsilon=1/20` (hL6 recommendation ii)?

**Result:** Yes, in a stronger full-profile form (one concrete fail-closed
obstruction; no closure claim). (A) [proved] For symmetric substitution, symbol
permutation preserves the whole cyclic mismatch profile and the whole noisy
mismatch-profile observation law (coupling `Y -> pi(Y)`). (B) [proved] For
every `L>=16`, `4|L`, the period-4 relabeling family
`S_pi^(L)=(pi(A),pi(C),pi(G),pi(T))^(L/4)` has 6 non-rotation balanced large-D
representatives (`D_eff=3L/4`, histogram `(L/4,L/4,L/4,L/4)`) with identical
full mismatch profile `M_d=L*[4∤d]`. Therefore no mismatch-count-only statistic
(any lag set, any sample size) can distinguish non-rotation-equivalent members.
(C) [model-boundary] This obstructs mismatch-count-only routes but not
label-sensitive per-symbol lag counts; the O(L log L) FFT evaluator remains the
certified route.

**Epistemic class:** proved finite/algebraic identity and explicit family;
distributional identity by coupling for symmetric substitution; no closure
claim.

**Assumptions:** M2 scope lock; `h=L`; symmetric substitution `epsilon=1/20`;
`L` divisible by 4 for the explicit family.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL7.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no universal large-D recovery; no
lower bound on all possible O(L) statistics; no obstruction to label-sensitive
or non-mismatch-count statistics; no M2 budget comparison to `N*(B,L,delta)`;
no milestone 2 closure.

**Recommended next packet:** either (i) give an explicit `O(L)`-per-read
label-sensitive placement-free statistic package (e.g. a small fixed set of
per-symbol lag agreements or a symbol-anchored fingerprint) that breaks the
permutation obstruction on an explicit larger balanced large-D class with a
finite-sample bound, or (ii) give a fail-closed obstruction for such
label-sensitive constant-lag packages on an explicit balanced large-D family
(with explicit constants), keeping the FFT all-lag evaluator as the certified
route.
