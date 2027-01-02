# h=L spread near-periodic: O(L) signed exact-match separator for the hL11/hL12 known-candidate witness pair (finite-sample certificate) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL13-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL12-506.md](spread-nearperiodic-hL12-506.md), which
proved that the hL11 all-lag pair-matrix-collision pair has separated full
noisy read laws and listed as open: "Whether an O(L)-computable statistic
separates this pair (or a parametric family containing it) within the M2 sample
budget is not settled." This note gives an explicit O(L)-per-read separator and
an explicit Hoeffding finite-sample certificate for the **known-candidate
two-element subclass** `{S1,S2}` (the hL11/hL12 witness pair, `L=8`). This is a
certified subclass only: it does not give a blind/uniform M2 algorithm, does
not compare to `N*(B,L,delta)`, and does not lift to a parametric family. No
merged note is edited, no leaf label is changed, and milestone 2 is not
claimed.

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
[verify_506_spread_nearperiodic_hL13.py](verify_506_spread_nearperiodic_hL13.py)
(stdlib only; `python3 -I`; exact integer/Fraction arithmetic, exhaustive over
`4^8 = 65536` read strings for the mean cross-check; `--mutate` flips one
assertion and exits 1).

## Question

hL12 open bullet (i): is there an O(L)-computable statistic that separates the
hL11/hL12 witness pair, with an explicit finite-sample certificate under the M2
budget model?

This note answers a restricted form: yes for the known-candidate pair subclass
`{S1,S2}` with an explicit O(L)-per-read statistic and an explicit Hoeffding
certificate (`n >= 606` suffices for `delta <= 1/8`). The blind/uniform M2
question (unknown candidate, uniform in `B,L,delta`, compared to
`N*(B,L,delta)`) remains open.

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

## 1. Witness pair (inherited preconditions)

```
S1 = ACAGTCTG
S2 = ACTGTCAG
```

(`L=8`, balanced histogram `(2,2,2,2)`, `D_eff=6=3L/4`, primitive,
non-rotation). hL11: `m(d,S1)=m(d,S2)` for every `d in {1,...,7}` (all-lag
cross-symbol pair-count mean matrices collide). hL12: the full noisy read laws
differ (32080/65536 strings differ; `TV ~ 0.92831`). [proved by hL11/hL12;
rechecked by verifier.]

## 2. O(L) signed exact-match statistic (proved)

Define the signed exact-match indicator

```
g(Y) := [Y == S1] - [Y == S2]  in  {-1, 0, 1}.
```

**Computability.** Evaluating `g(Y)` requires comparing the length-`L` read `Y`
to `S1` and to `S2`: at most `2L = 16` character comparisons, `O(1)` auxiliary
memory beyond the read and the two candidate strings. This is `O(L)` per read
and `O(nL)` total for `n` reads, word-RAM. [proved by definition.]

## 3. Exact separation constants (proved)

For `epsilon=1/20`, `L=8`:

```
P_{S1}(S1) = P_{S2}(S2) = 13928645959313 / 167961600000000,
P_{S1}(S2) = P_{S2}(S1) = 8575431313    / 167961600000000.
```

Therefore

```
E[g | S1] = P_{S1}(S1) - P_{S1}(S2) =  108750551 / 1312200000  =:  gamma,
E[g | S2] = P_{S2}(S1) - P_{S2}(S2) = -108750551 / 1312200000  = -gamma,
gamma = 108750551/1312200000 ~ 0.082876505868.
```

The separation is `E[g|S1] - E[g|S2] = 2*gamma = 108750551/656100000
~ 0.165753011736 > 0`. [proved by exact integer/Fraction arithmetic; exhaustive
mean cross-check over all `4^8` strings passes in verifier.]

## 4. Finite-sample Hoeffding certificate (certified subclass)

**Assumption (known-candidate subclass).** The true source is in `{S1,S2}` and
both candidate strings are given. This is a restriction; the M2 estimator does
not receive `h` or `B` but this note does not remove the known-candidate
assumption.

Let `Y_1,...,Y_n` be iid reads and `G_n := (1/n) * sum_{i=1}^n g(Y_i)`.

**Decision rule.** Declare `S1` if `G_n > 0`, else declare `S2`.

**Certificate.** [proved by Hoeffding's inequality] Since `g(Y_i) in [-1,1]`
(range 2) and `E[g|S1]=gamma`, Hoeffding gives

```
P_{S1}(G_n <= 0) = P_{S1}(G_n - gamma <= -gamma) <= exp(-n * gamma^2 / 2).
```

Symmetrically `P_{S2}(G_n >= 0) <= exp(-n * gamma^2 / 2)`. (The `G_n == 0` tie
is assigned to `S2`, which is harmless for the `S1` error bound and counted in
the `S2` bound.) Thus the error probability under either candidate is at most
`exp(-n * gamma^2 / 2)`.

For `0 < delta <= 1/8`, it suffices that

```
n >= 2 * ln(1/delta) / gamma^2.
```

Using the rational bound `ln(8) <= 52/25 = 2.08` (verified: `2.08 >= ln(8)`),
a sufficient explicit constant for all `delta <= 1/8` is

```
n >= 2 * (52/25) / gamma^2
  = 550998028800000000 / 909744795600277
  ~ 605.662194,
```

so `n = 606` reads suffice for `delta <= 1/8`. The corresponding Hoeffding
error bound is `exp(-606 * gamma^2 / 2) <= 0.124785363056 < 1/8`. [proved by
exact rational arithmetic plus the rational upper bound for `ln(8)`.]

**Cost.** `O(L)` per read, `O(nL)` total, `O(1)` working memory (one running
sum). This matches the M2 per-read/runtime shape on this subclass. [proved by
definition.]

## 5. Boundary / what this does NOT prove

- This is a **known-candidate two-element** certificate. It uses the identities
  of `S1,S2` as the two comparators; it does not identify an unknown source from
  the full M2 class.
- No comparison to `N*(B,L,delta)` is made (and `N*` is not computed here).
- No uniform-in-`B` / uniform-in-`L` / unknown-length claim.
- No parametric family lift (hL12 recommendation ii remains open).
- No blind O(L) separator for this pair without candidate knowledge.
- No lower bound against all O(L) statistics.
- No M2 closure.

## Boundary

- [proved] For the hL11/hL12 witness pair (`L=8`, `epsilon=1/20`), the signed
  exact-match statistic `g(Y)=[Y==S1]-[Y==S2]` is O(L)-computable and has exact
  mean gap `gamma=108750551/1312200000` under `S1` vs `S2`.
- [proved] Known-candidate decision rule (`G_n>0 => S1`, else `S2`) has error
  `<= exp(-n*gamma^2/2)`; `n=606` reads suffice for `delta<=1/8`.
- [open] Blind (unknown-candidate) O(L) separator for this pair within M2
  budget, compared to `N*(B,L,delta)`.
- [open] Parametric larger-L family lift with full-law separation/identity
  classification (hL12 recommendation ii).
- [open] No all-L / all-B uniform claim; no lower bound against all O(L)
  statistics; no milestone 2 closure.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL13.py` (prints
  `verify_506_spread_nearperiodic_hL13: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL12-506.md](spread-nearperiodic-hL12-506.md)
- [spread-nearperiodic-hL11-506.md](spread-nearperiodic-hL11-506.md)
- [spread-nearperiodic-hL10-506.md](spread-nearperiodic-hL10-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Is there an O(L)-computable statistic separating the hL11/hL12
all-lag pair-matrix-collision witness pair, with an explicit finite-sample
certificate (M2 budget shape)?

**Result:** Certified subclass (known-candidate pair only; no closure claim).
(A) [proved, hL11/hL12 preconditions] `S1=ACAGTCTG`, `S2=ACTGTCAG` (`L=8`,
`epsilon=1/20`) collide on all-lag pair-count mean matrices but have different
full noisy read laws. (B) [proved] The signed exact-match statistic
`g(Y)=[Y==S1]-[Y==S2] in {-1,0,1}` is O(L)-computable per read (two length-L
comparisons). (C) [proved] Exact means: `E[g|S1]=108750551/1312200000 = gamma`,
`E[g|S2]=-gamma`, `P_{S1}(S1)=P_{S2}(S2)=13928645959313/167961600000000`,
`P_{S1}(S2)=P_{S2}(S1)=8575431313/167961600000000`. (D) [proved] Hoeffding
certificate for the known-candidate decision rule (`G_n>0 => S1` else `S2`):
error `<= exp(-n*gamma^2/2) <= delta` for
`n >= 2*ln(1/delta)/gamma^2`; with `ln(8)<=52/25`, `n=606` reads suffice for
`delta<=1/8` (Hoeffding bound `<=0.124785363056`).

**Epistemic class:** proved finite exact computation + standard Hoeffding bound
(exact rational constants; exhaustive 4^8 mean cross-check).

**Assumptions:** M2 scope lock; $h=L=8$; symmetric substitution $epsilon=1/20$;
uniform start; oriented reads; **known-candidate subclass** `{S1,S2}` (both
candidate strings given); no comparison to $N*(B,L,\delta)$.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL13.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no blind/uniform M2 algorithm; no unknown-
candidate separator; no comparison to $N*(B,L,\delta)$; no parametric large-$L$
family lift; no lower bound against all $O(L)$ statistics; no all-$L$/all-$B$
uniform claim; no milestone 2 closure.

**Recommended next packet:** either (i) give a blind $O(L)$-computable separator
for this same witness pair (no candidate identity given to the estimator, only
the M2 read stream) with an explicit finite-sample certificate, or (ii) lift
the hL11 all-lag pair-matrix-collision family to a parametric larger-$L$ family
and classify full-law separation vs identity with explicit constants
(hL12 recommendation ii), so the obstruction/certificate boundary is not an
$L=8$ artifact.
