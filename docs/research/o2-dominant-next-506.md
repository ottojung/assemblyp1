# Order-2 (pair) length meter for dominant-run truths: Lemma PM, BAL narrowing, and the pair-balance obstruction (#506, exactly `epsilon = 1/20`)

Status: research note; not audited; not Lean-checked. 2026-12-26, written
against `origin/optimal-noisy` at `e57703ea` in a clean worktree. It builds on
the merged and audited
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (Theorem RM,
Lemma LM, Proposition DOM-COV, §7 obstructions BAL/TWO) and on
[almost-constant-proposer-506.md](almost-constant-proposer-506.md) (Lemma S,
Lemma V). No leaf label is changed, no merged note is edited, and milestone 2
is not claimed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Every claim carries one of the labels [proved], [numerical] or [judgement].
[proved] means proved here, or composed here from cited results at their
stated scope.

## Plain-words summary

`medium-and-dominant-runs-506.md` closes the dominant-run gap when some
letter's share in the genome differs from its share in the run word (route D of
Lemma LM), and it closes homopolymer dominant runs by route A. It leaves
`BAL`: a dominant run whose word has the same 1-mer shares as the rest of the
genome, so every 1-mer meter is blind (`delta_b = 0` for every letter).

This note takes the next smallest statistic: contiguous letter pairs. The
pair count `ab` is corrected for noise by the same per-letter inverse channel,
applied independently to the two positions of the pair. The resulting
order-2 meter has the same mean/variance/margin shape as Lemma LM, with a
factor `3 rho^2` in place of `rho - 1` because adjacent pairs overlap by one
observed position. It covers `BAL` exactly: `BAL` is 1-mer balanced but has
off-share 2-mers with `delta^{(2)}_{ab} != 0` and a large margin. It does not
cover a genome whose 2-mer composition is also balanced against the run word;
that is the remaining obstruction (PBAL).

## 0. Conventions

As in [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §0.
`epsilon = 1/20`, `lambda_chan = 14/15`, channel `K(a|a)=19/20`,
`K(b|a)=1/60` for `b != a`, inverse channel `M(b,b)=59/56`,
`M(b,y)=-1/56` for `y != b`, `rho = 3307/3136 = E[M(b,Y)^2 | X=b]`, and
`rho_off = 59/3136 = E[M(b,Y)^2 | X!=b] <= rho`. For a read `Y` from source
start `s`, positions are conditionally independent given `S`.

Fix one run class `P` of primitive period `p = |P| >= 1` in the sense of
Lemma ST / Theorem RM. For a contiguous pair `ab in Sigma^2` write

* `n_{ab}(P) = #{i in Z_p : P_i = a, P_{i+1}=b}` (circular in `P`);
* `f_{ab}(S) = c(ab)` = number of cyclic occurrences of `ab` in `S`;
* `L'' = p * floor((L-1)/p)`, so `L'' <= L-1`, `L''` is a multiple of `p`,
  and `L'' >= L-p >= (L+1)/2` when `p <= (L-1)/2`;
* `N_{ab}(s; L'') = #{i in 0..L''-1 : S_{s+i}=a, S_{s+i+1}=b}` (contiguous
  pairs in the linear window `S[s, s+L''+1)`);
* `d^{(2)}_{ab}(s) = N_{ab}(s;L'')/L'' - n_{ab}(P)/p`;
* `delta^{(2)}_{ab} = p f_{ab}(S) - n_{ab}(P) h`;
* `V^{(2)}_{ab} = (1/h) sum_{s in Z_h} (d^{(2)}_{ab}(s))^2`.

The order-2 meter statistic of a read `Y` is

`W_{ab}(Y) = sum_{i=0}^{L''-1} M(a,Y_i) M(b,Y_{i+1})`,  `Z^{(2)}_{ab}(Y) = W_{ab}(Y)/L''`.

## 1. Lemma PM (pair meter)

**Lemma PM.** [proved; verifier [A]–[C]] Let `S` be a circular word of length
`h > L`, let `P` be a run class of period `p >= 1`, and let `ab in Sigma^2`.

1. *(Mean identity.)* `E Z^{(2)}_{ab} = f_{ab}(S)/h` for a uniformly placed
   noisy read.
2. *(Delta identity.)* `delta^{(2)}_{ab} = p sum_{s in Z_h} d^{(2)}_{ab}(s)`.
3. *(Run interior.)* If the whole window `S[s, s+L''+1)` lies inside a
   `P`-periodic match, then `d^{(2)}_{ab}(s) = 0`.
4. *(Conditional variance.)* `Var(Z^{(2)}_{ab} | s) <= 3 rho^2 / L''`.
   Consequently `Var(Z^{(2)}_{ab}) <= 3 rho^2 / L'' + V^{(2)}_{ab}`.
5. *(Route P-D margin.)* Suppose `J=1` (one run class), winding `w`,
   `p < h/2`, and `delta^{(2)}_{ab} != 0`. Let `C = h - p*w` and let
   `F^{(2)}_{ab}` be the number of cyclic `ab`-occurrences whose two positions
   are not both inside the `P`-run body. Then
   `f_{ab}(S) = F^{(2)}_{ab} + w*n_{ab}(P)` and
   `delta^{(2)}_{ab} = p*F^{(2)}_{ab} - n_{ab}(P)*C`, which is independent of
   `w` (computable from `G_S`/boundary phases, as `C` is by Lemma LM(4)). Let
   `z` be the true mean `f_{ab}(S)/h`. If
   `|z_hat - z| <= |delta^{(2)}_{ab}|/(3 h^2)`, then
   `h_hat = delta^{(2)}_{ab} / (p z_hat - n_{ab}(P))` satisfies
   `|h_hat - h| <= 2p/5 < p/2`; if moreover `p <= h/4`, then
   `|h_hat - h| <= 4p/11 < p/2`. Therefore `w = round((h_hat - C)/p)` recovers
   the winding.
6. *(Homopolymer / absent-pair case.)* If `n_{ab}(P)=0` and `delta^{(2)}_{ab}
   != 0` (in particular `p=1`, `P != ab` as a cyclic pair source), then
   `L'' V^{(2)}_{ab} <= (delta^{(2)}_{ab})^2 / h <= (delta^{(2)}_{ab})^2`.

*Proof.* (1) For fixed `s`, `E[M(a,Y_i)M(b,Y_{i+1}) | s] = 1[S_{s+i}=a,
S_{s+i+1}=b]` by independence of the two observed positions and Lemma S(a).
Summing over `i` gives `E[W_{ab}|s] = N_{ab}(s;L'')`. Averaging over `s` and
using `sum_s N_{ab}(s;L'') = L'' f_{ab}(S)` (each cyclic occurrence is counted
in exactly `L''` starts) gives the claim.

(2) `sum_s d^{(2)}_{ab}(s) = f_{ab}(S) - h n_{ab}(P)/p = delta^{(2)}_{ab}/p`.

(3) If `S[s, s+L''+1)` is `P`-periodic, then, because `p | L''`, the `L''`
contiguous pairs form `L''/p` complete cyclic periods of `P`; hence
`N_{ab}(s;L'') = (L''/p) n_{ab}(P)`.

(4) Let `X_i = M(a,Y_i)M(b,Y_{i+1}) - E[X_i|s]`. Then `E[X_i|s]=0`,
`E[X_i^2|s] <= E[M(a,Y_i)^2 M(b,Y_{i+1})^2|s] <= rho^2` (conditional
independence of `Y_i, Y_{i+1}`). Also `X_i` is independent of `X_j` given `s`
when `|i-j| >= 2`. For adjacent terms,
`|Cov(X_i,X_{i+1}|s)| <= (Var(X_i|s)+Var(X_{i+1}|s))/2`. Therefore
`Var(sum_{i=0}^{L''-1} X_i | s) <= 3 sum_{i=0}^{L''-1} Var(X_i|s) <= 3 L'' rho^2`
(for `L''>=2`; trivial for `L''==1`), and division by `(L'')^2` gives
`3 rho^2/L''`. The law of total variance gives the second inequality.

(5) For the `J=1` decomposition, the run is a single `P`-periodic block of
winding `w`. Cyclic contiguous pairs whose two positions lie wholly inside this
block form `w` complete cyclic periods of `P` and contribute `w*n_{ab}(P)`. The
remaining cyclic pairs touch the non-run graph or a run/non-run boundary; their
count `F^{(2)}_{ab}` is determined by `G_S` and boundary phases and is
independent of `w`, because increasing `w` inserts complete `P`-periods inside
the run body. Hence `f_{ab}(S) = F^{(2)}_{ab} + w*n_{ab}(P)` and
`delta^{(2)}_{ab} = p*f_{ab}(S) - n_{ab}(P)*h = p*F^{(2)}_{ab} - n_{ab}(P)*C`,
which is winding-free (and `C` is known exactly by Lemma LM(4)). Exactly as
Lemma LM(4), `p*z - n_{ab}(P) = delta^{(2)}_{ab}/h`, so `h_hat = h/(1+u)` with
`|u| = p*h*|z_hat-z| / |delta^{(2)}_{ab}| <= p/(3h)`. For `p<h/2` this is
`<1/6` and `|h_hat-h| <= (p/3)/(5/6)=2p/5 < p/2`; for `p<=h/4` it is
`<=1/12` and `|h_hat-h| <= (p/3)/(11/12)=4p/11 < p/2`.

(6) If `n_{ab}(P)=0` then `d^{(2)}_{ab}(s) = N_{ab}(s;L'')/L'' >= 0` and
`sum_s d^{(2)}_{ab}(s) = f_{ab}(S) = delta^{(2)}_{ab}/p`. Also
`N_{ab}(s;L'') <= min(L'', f_{ab}(S))`, hence
`sum_s (d^{(2)}_{ab}(s))^2 <= (min(L'',f_{ab})/L'') * f_{ab}` and
`L'' V^{(2)}_{ab} <= min(L'',f_{ab}) * f_{ab} / h <= f_{ab}^2 / h
= (delta^{(2)}_{ab})^2/(p^2 h) <= (delta^{(2)}_{ab})^2/h`.  `[]`

**Remark (cost).** [judgement, by the same calculation as Proposition LM-cost]
The variance term is `3 rho^2/L'' = O(1/L)`, the same scale as Lemma LM.
A Bernstein sample size of the same order `O(h^4 log X / L)` therefore gives
the margin of (5) at a fixed confidence. The exact constant is larger by a
factor about `3 rho^2/(rho-1) ~ 61` than the 1-mer meter's `rho-1` term, but
this is still far below the dominant `H^4/L` budget term once multiplied by
the same `h^4` precision target; no constant is claimed here.

## 2. Dominant-run consequences

**Proposition O2-DOM (pair meter narrows BAL).** [proved for the BAL witness
and the PM identities/margins; general route P-A/P-D reduction sketch given
Theorem RM hypotheses and PM(5) decomposition; numerical witness values] Let
`S in C_506(L)`, `L>=400`, `h>L`, and assume the dominant-run / run-structure
hypotheses of Theorem RM for one class `P` except the 1-mer meter condition
(L*). Suppose in addition that some pair `ab` has `delta^{(2)}_{ab} != 0` and
`L'' V^{(2)}_{ab} <= (delta^{(2)}_{ab})^2` (route P-D), or that `ab` occurs in
`S` and in no run class (route P-A, defined analogously to Lemma LM(3)). Then,
at the level of a reduction sketch given the RM hypotheses and the PM(5) `J=1`
decomposition, the exact-graph + winding-by-meter argument of Theorem RM
carries over with `Z^{(2)}_{ab}` in place of `Z_b`; this note does not package
that instantiation as a theorem-level branch.

In particular the BAL witness of
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §6
(`S = (AC)^2475 + shuffle(25 A, 25 C)`, `h=5000`, `L=1000`, `P=AC`) is 1-mer
balanced (`delta_A=delta_C=delta_G=delta_T=0`) but 2-mer off-share:

| pair | `delta^{(2)}` | `L'' V^{(2)}` | ` (delta^{(2)})^2` | condition |
|---|---:|---:|---:|---|
| `AA` | 26 | 0.033619 | 676 | yes |
| `AC` | -26 | 0.033326 | 676 | yes |
| `CA` | -26 | 0.033345 | 676 | yes |
| `CC` | 26 | 0.033257 | 676 | yes |

[numerical, verifier [D]].

The DOM4 and TWO witnesses also have off-share 2-mers satisfying route P-D
with respect to the stated dominant class (`ACGT` for DOM4, `A` for TWO)
[numerical, verifier [E]]. This does not by itself close TWO, because TWO's
open obstruction in Theorem RM is the absence of a theorem-level route when
every letter is used by some run word and `J>=2`; the pair statistic is a
natural candidate but needs the full run-structure / multi-class bookkeeping
to be promoted to a branch claim. [judgement]

**Obstruction PBAL (pair-balanced dominant run).** [proved as a no-go for the
order-2 meter; not a general impossibility] If `J=1` and
`delta^{(2)}_{ab}=0` for every `ab in Sigma^2`, then the order-2 meter gives
no length information: every pair mean equals `n_{ab}(P)/p` and the route P-D
margin is vacuous. This is the order-2 analogue of BAL. No such witness is
exhibited here. [judgement] A natural next statistic is order 3 (contiguous
triples) with the same dependency-degree argument.

**Obstruction remains from Theorem RM.** [imported] SHADOW, SAMECTX, balanced
composition at all orders not ruled out here, `J>=2` multi-class cases without
an absent/off-share pair route in the theorem, (R5), periods above `L/2`,
and `h=L` remain open as stated in
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §7.

## 3. Verifier

[verify_o2_dominant_next_506.py](../../scripts/verify_o2_dominant_next_506.py)
(standard library, deterministic) checks:

* `[A]` mean identity and delta identity on planted `J=1` words (960 cases);
* `[B]` conditional-variance bound `Var(Z^{(2)}_{ab}|s) <= 3 rho^2 / L''` and
  `d^{(2)}_{ab}(s)=0` inside a long `P`-match (3360 cases);
* `[C]` homopolymer `p=1` route P-D bound `L'' V^{(2)} <= delta^2/h`;
* `[D]` BAL witness: 1-mer balanced, 2-mer off-share, route P-D condition,
  exact meter recovers `h`;
* `[E]` DOM4 and TWO dominant-class off-share 2-mer status.

Normal run prints `OK` and exits 0. `--mutate` exits 1 after reporting the
BAL 1-mer/2-mer separation (the mutated claim "1-mer balanced implies 2-mer
balanced" is false).

## 4. Scope / non-claims

* No closure claim for O2, E13, LC-O2, or milestone 2.
* No new theorem-level branch is added to the audited `XREP-RM` family; this
  note gives the statistic and obstruction narrowing only.
* The read-cost constant for a 2-mer branch is not derived; only the
  variance/margin shape is proved.
* No claim about other noise rates.

## References

* [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (audited)
* [medium-and-dominant-runs-506-review.md](medium-and-dominant-runs-506-review.md)
* [almost-constant-proposer-506.md](almost-constant-proposer-506.md)
* [composition3-promise-506.md](composition3-promise-506.md)
* [list-completeness-map-506.md](list-completeness-map-506.md)
* [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
