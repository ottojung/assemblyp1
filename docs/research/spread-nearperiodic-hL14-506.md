# h=L spread near-periodic: order-2 blind pair-statistic obstruction and an order-3 blind separator for the hL11 witness pair (finite-sample certificate) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL14-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL13-506.md](spread-nearperiodic-hL13-506.md), which
gave a non-blind (candidate-identity-using) O(L) signed exact-match separator
for the known-candidate pair subclass and listed as open (i): "give a blind
O(L)-computable separator for this same witness pair (no candidate identity
given to the estimator, only the M2 read stream) with an explicit finite-sample
certificate...". This note gives a small exact boundary for that pair: every
order-<=2 linear-window read indicator statistic has identical expectation under
`S1` and `S2` (an expectation obstruction, proved from hL11 plus the
uniform-start factorization), while the explicit blind contiguous-order-3
statistic `T_ACA(Y) := # {j : Y_j Y_{j+1} Y_{j+2} = ACA}` separates the same
pair with an explicit Hoeffding finite-sample certificate under known-pair
calibration. This is a certified subclass/boundary only: it does not give a
blind/uniform M2 algorithm, does not compare to `N*(B,L,delta)`, does not rule
out other blind statistics, and does not lift to a parametric family. No merged
note is edited, no leaf label is changed, and milestone 2 is not claimed.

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
[verify_506_spread_nearperiodic_hL14.py](verify_506_spread_nearperiodic_hL14.py)
(stdlib only; `python3 -I`; exact integer/Fraction arithmetic, exhaustive over
`4^8 = 65536` read strings for the ACA-mean cross-check; `--mutate` flips one
assertion and exits 1).

## Question

hL13 open bullet (i), sharpened to one exact step: for the hL11/hL12 witness
pair, is there an explicit blind O(L)-computable statistic (no candidate
identity in the statistic) that separates the pair with an explicit
finite-sample certificate, and where is the order boundary among low-order
linear read statistics?

This note answers the sharpened form: order <= 2 linear-window read indicator
statistics are expectation-obstructed (identical expectation) for this pair;
the contiguous order-3 ACA-count is a blind O(L) separator with an explicit
known-pair Hoeffding certificate (`n >= 403` suffices for `delta <= 1/8`). The
fully blind unknown-candidate/uniform M2 question remains open.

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
non-rotation). hL11: `m(d,S1)=m(d,S2)` for every `d in {1,...,7}`; all
cross-symbol pair-count mean matrices `E[N^Y(d)|S]` collide for every lag.
hL12: the full noisy read laws differ. [proved by hL11/hL12; rechecked by
verifier.]

## 2. Uniform-start factorization for linear-window k-gram expectations (proved)

Let `p = (p_0,...,p_{k-1}) in Sigma^k` be a contiguous pattern and let

```
T_p(Y) := sum_{j=0}^{L-k} 1{Y_j=p_0, ..., Y_{j+k-1}=p_{k-1}}
```

be its linear-read contiguous count (`L-k+1` possible start positions in the
read). Since `Y_j = S_{R+j} + noise` with independent symmetric noise and `R`
uniform on `Z_L`,

```
E[T_p(Y) | S] = sum_{j=0}^{L-k} (1/L) * sum_{r=0}^{L-1}
                  prod_{i=0}^{k-1} f_{p_i}(S_{r+j+i})
              = (L-k+1) * (1/L) * sum_{k'=0}^{L-1} prod_{i=0}^{k-1} f_{p_i}(S_{k'+i})
              = (L-k+1) * E_circ^{(k)}(p | S),
```

where `E_circ^{(k)}(p|S) := (1/L) sum_{k'=0}^{L-1} prod_{i=0}^{k-1} f_{p_i}(S_{k'+i})`
is the circular noisy k-gram expectation (the reindexing `k' = r+j mod L` makes
the inner sum independent of `j`). [proved by reindexing; checked for k=2,3 in
verifier.]

## 3. Order-2 expectation obstruction (proved)

**Proposition 1 (order <= 2 linear-window obstruction).** [proved]

For the hL11 witness pair `S1,S2` at `L=8, epsilon=1/20`:

- (Order 1) For every symbol `a in Sigma` and every read position `j`,
  `P(Y_j==a | S1) = P(Y_j==a | S2) = 1/4`.
- (Order 2) For every lag `d in {1,...,7}`, every read-window start
  `j` with `j+d <= L-1`, and every symbol pair `(a,b)`,
  `E[1{Y_j=a, Y_{j+d}=b} | S1] = E[1{Y_j=a, Y_{j+d}=b} | S2]`.
  Equivalently, every linear-window lag-`d` pair expectation equals
  `(L-d) * E_circ^{(2)}((a,b), d | S)` and the circular noisy pair matrix
  collides for `S1,S2` at every lag.

Consequently any statistic that is a linear combination of singleton and/or
pair indicator features of a read (including all linear-window lag-pair count
statistics) has identical expectation under `P_{S1}` and `P_{S2}` and therefore
cannot separate this pair by expectation. [proved by factorization + hL11
collision + balanced histogram.]

*Proof of order 1.* For balanced `S` of length 8, `(1/L) sum_k f_a(S_k) =
(2*alpha + 6*beta)/8 = (38/20 + 6/60)/8 = (2)/8 = 1/4`. Uniform start gives
the same value at every read position. [proved]

*Proof of order 2.* By the factorization with `k=2`,
`E_pair_linear(S,d,a,b) = (L-d) * E_circ^{(2)}((a,b),d|S)`, and
`E_circ^{(2)}((a,b),d|S) = (1/L) sum_k f_a(S_k) f_b(S_{k+d})` is the noisy
linear image of the circular source pair matrix. hL11 gives
`C^{(2)}_{a,b}(S1,d)=C^{(2)}_{a,b}(S2,d)` for all `a,b,d`; the same linear
channel image therefore collides. [proved; verifier checks all 7*16 cases.]

**Boundary of Proposition 1.** This rules out expectation separation by order
<= 2 linear indicator statistics only. It does not rule out nonlinear functions
of pair features, higher-order statistics, or whole-read statistics. hL12 shows
the full laws differ. [proved boundary statement]

## 4. Blind contiguous order-3 separator (proved, known-pair calibration)

Define the blind contiguous-order-3 count

```
T_ACA(Y) := sum_{j=0}^{L-3} 1{Y_j == 'A', Y_{j+1} == 'C', Y_{j+2} == 'A'}
            in {0, ..., L-2}.
```

**Blindness / computability.** `T_ACA` depends only on the read `Y` (a fixed
pattern `ACA`), not on `S1` or `S2`. It is computable by one left-to-right scan
of the read: `O(L)` time, `O(1)` auxiliary memory. [proved by definition.]

**Separation constants.** The circular contiguous-triple counts are

```
C3(S1, ACA) = 1,   C3(S2, ACA) = 0,
```

and the symmetric difference of circular contiguous triples of `S1,S2` is
exactly `{ACA, ACT, AGA, AGT, TCA, TCT, TGA, TGT}` (8 triples; `S1`-only
`{ACA,AGT,TCT,TGA}`, `S2`-only `{ACT,AGA,TCA,TGT}`). [proved]

The noisy circular/linear expectations for `ACA` are

```
E_circ^{(3)}(ACA | S1) = 23171/216000,
E_circ^{(3)}(ACA | S2) = 1219/216000,
E[T_ACA | S1] = (L-2) * E_circ^{(3)}(ACA | S1) = 23171/36000,
E[T_ACA | S2] = (L-2) * E_circ^{(3)}(ACA | S2) = 1219/36000,
gap := E[T_ACA | S1] - E[T_ACA | S2] = 686/1125 = 0.609777...
```

(Exhaustive cross-check: summing `T_ACA(y) * W_S(y) / (L*60^L)` over all
`4^8` read strings gives the same means.) [proved by exact Fraction arithmetic
and exhaustive enumeration.]

## 5. Finite-sample Hoeffding certificate (certified subclass)

**Assumption (known-pair calibration).** The true source is in `{S1,S2}` and the
decision direction/threshold for this pair is fixed in advance. The statistic
`T_ACA` itself is blind; the calibration is not.

Let `Y_1,...,Y_n` be iid reads and `G_n := (1/n) sum_{i=1}^n T_ACA(Y_i)`.
Let `mid := (E[T_ACA|S1] + E[T_ACA|S2]) / 2 = 271/800`.

**Decision rule.** Declare `S1` if `G_n > mid`, else declare `S2`.

**Certificate.** [proved by Hoeffding's inequality] Since
`T_ACA(Y_i) in {0,...,6}` has range `R_T = 6` and
`E[T_ACA|S1] - mid = mid - E[T_ACA|S2] = gap/2 = 343/1125`,

```
P_{S1}(G_n <= mid) <= exp(-2 * n * (gap/2)^2 / R_T^2)
                    = exp(-n * 117649 / 22781250),
P_{S2}(G_n >= mid) <= exp(-n * 117649 / 22781250).
```

For `0 < delta <= 1/8`, using the rational bound `ln(8) <= 52/25` (since
`2.08 >= ln(8)`), it suffices that

```
n >= (52/25) * 22781250 / 117649 = 47385000 / 117649 = 402 + 94402/117649,
```

so `n = 403` reads suffice for `delta <= 1/8`. The corresponding Hoeffding
error bound is `<= exp(-403 * 117649 / 22781250) <= 0.12478 < 1/8`.
(`n=402` does not satisfy this rational certificate.) [proved by exact rational
arithmetic plus the rational upper bound for `ln(8)`.]

**Cost.** `O(L)` per read, `O(nL)` total, `O(1)` working memory (one running
sum). This matches the M2 per-read/runtime shape on this calibrated subclass.
[proved by definition.]

## 6. Boundary / what this does NOT prove

- This is a **known-pair-calibrated** certificate. The statistic is blind but
  the threshold/direction is fixed for `{S1,S2}`; it is not an unknown-candidate
  M2 selector.
- No comparison to `N*(B,L,delta)` is made (and `N*` is not computed here).
- No uniform-in-`B` / uniform-in-`L` / unknown-length claim.
- No parametric family lift.
- No claim that `T_ACA` is optimal among blind statistics; no lower bound
  against all O(L) or all blind statistics.
- The order-2 obstruction is an expectation obstruction for linear indicator
  statistics, not a total-variation or impossibility obstruction.
- No M2 closure.

## Boundary

- [proved] For the hL11/hL12 witness pair (`L=8`, `epsilon=1/20`), every
  order-1 and every lag-`d` linear-window pair indicator statistic has
  identical expectation under `S1` and `S2` (uniform-start factorization +
  hL11 pair-matrix collision).
- [proved] The blind contiguous order-3 statistic `T_ACA(Y)=#ACA` is
  O(L)-computable and has exact mean gap `686/1125` under `S1` vs `S2`.
- [proved] Known-pair-calibrated decision rule (`G_n > 271/800 => S1`) has
  Hoeffding error `<= exp(-n*117649/22781250)`; `n=403` reads suffice for
  `delta<=1/8`.
- [open] Fully blind/unknown-candidate O(L) separator for this pair (no
  pair-specific calibration) within M2 budget, compared to `N*(B,L,delta)`.
- [open] Parametric larger-L family lift with full-law separation/identity
  classification (hL12 recommendation ii).
- [open] No all-L / all-B uniform claim; no lower bound against all O(L) blind
  statistics; no milestone 2 closure.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL14.py` (prints
  `verify_506_spread_nearperiodic_hL14: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-hL13-506.md](spread-nearperiodic-hL13-506.md)
- [spread-nearperiodic-hL12-506.md](spread-nearperiodic-hL12-506.md)
- [spread-nearperiodic-hL11-506.md](spread-nearperiodic-hL11-506.md)
- [spread-nearperiodic-hL10-506.md](spread-nearperiodic-hL10-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Is there an explicit blind O(L)-computable statistic separating
the hL11/hL12 witness pair with an explicit finite-sample certificate, and what
is the order boundary among low-order linear read statistics?

**Result:** Certified subclass/boundary (known-pair calibration; no closure
claim). (A) [proved, hL11/hL12 preconditions] `S1=ACAGTCTG`, `S2=ACTGTCAG`
(`L=8`, `epsilon=1/20`) collide on all-lag pair-count mean matrices but have
different full noisy read laws. (B) [proved] Uniform-start factorization:
for contiguous k-grams, `E[T_p(Y)|S] = (L-k+1) * E_circ^{(k)}(p|S)`. (C)
[proved] Order-2 expectation obstruction: every order-1 marginal is `1/4` and
every linear-window lag-d pair expectation equals `(L-d)*E_circ^{(2)}(d,S)` and
collides for `S1,S2` for all `d,a,b`; hence no linear combination of singleton/
pair indicator features separates this pair by expectation. (D) [proved] Blind
contiguous order-3 separator `T_ACA(Y)=#ACA` (O(L), read-only) has
`E[T_ACA|S1]=23171/36000`, `E[T_ACA|S2]=1219/36000`, gap `686/1125`; the
separating contiguous triples are exactly the 8-triple symmetric difference of
the two circular genomes. (E) [proved] Known-pair-calibrated Hoeffding
certificate (`G_n > 271/800 => S1`): error
`<= exp(-n*117649/22781250) <= delta` for `n >= (52/25)*22781250/117649`;
`n=403` reads suffice for `delta<=1/8`.

**Epistemic class:** proved finite exact computation + standard Hoeffding bound
(exact rational constants; exhaustive 4^8 mean cross-check).

**Assumptions:** M2 scope lock; $h=L=8$; symmetric substitution $epsilon=1/20$;
uniform start; oriented reads; **known-pair calibration** for the decision rule
(statistic itself is blind); no comparison to $N*(B,L,\delta)$.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL14.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no blind unknown-candidate M2 algorithm; no
comparison to $N*(B,L,\delta)$; no parametric large-$L$ family lift; no lower
bound against all $O(L)$ or all blind statistics; no nonlinear-pair-feature
impossibility claim; no all-$L$/all-$B$ uniform claim; no milestone 2 closure.

**Recommended next packet:** either (i) give a fully blind (no pair-specific
calibration, or calibration derived from the read stream alone) $O(L)$-computable
separator/certificate for this same witness pair with explicit constants, or
(ii) lift the order-2 obstruction + order-3 separation boundary to a parametric
larger-$L$ family containing this pair (hL12 recommendation ii), making the
order boundary non-artifact-of-$L=8$.
