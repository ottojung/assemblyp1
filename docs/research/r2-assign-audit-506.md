# Independent audit of the R2 all-read assignment note (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent audit.** Session 50, 2026-12-13, branch
`research/506-s50-assignaudit-20261213`, based on
`origin/research/506-s50-assign-20261213` (`67d87dee`, itself based on
`origin/optimal-noisy` `1cb7e820`). I wrote neither the audited note nor its
verifier. Audited objects: [r2-assign-506.md](r2-assign-506.md) and
[verify_506_r2_assign.py](verify_506_r2_assign.py) at `67d87dee`. Exactly
`epsilon = 1/20` symmetric substitution throughout; no other noise rate is
considered. No Lean, no manuscript change, no milestone completion.
**`(SUP')` on all of `R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain
open.**

Audit verifier: [verify_506_r2_assign_audit.py](verify_506_r2_assign_audit.py)
(1089 exact checks; standard library and `fractions.Fraction` only; exact
`int`/`Fraction` arithmetic; rigorous rational interval bounds for logarithms
and square roots; no floating point in any assertion; no randomness). Run
`python3 docs/research/verify_506_r2_assign_audit.py`.

Read in addition, on `origin/optimal-noisy` at `60d4e40d`: the repaired
`r2-sup5-506.md`, `r2-sup6-506.md` and their verifiers (merged from the
independent sup5/sup6 audit `a9207093` and the fix `07fb792a`); the sup4 note
`r2-sup4-506.md` (`521701df`) and its independent audit `r2-sup4-audit-506.md`
(`origin/research/506-s50-sup4audit-20261213`, `1e9206ed`); the repaired
sup3 note [r2-sup3-506.md](r2-sup3-506.md) on this branch;
[x8-route-506.md](x8-route-506.md) and its audit
[x8-route-audit-506.md](x8-route-audit-506.md); and the definition sources
cited in Sec. 1.2 of the audited note.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma 2.1 (a nearby window certifies the component) | **PASS.** |
| 2 | Lemma 2.2 (radius and misassignment threshold) | **FAIL as stated.** Items (2) and (3) are false when the procedure assigns nothing (there is no window within `D`): exact counterexample in Sec. 2.2. **PASS with the added hypothesis "if `G(Y)` is assigned"**; the proof then works. |
| 3 | The assignment is *exactly* NN at radius `D1`, both directions | **PASS with repairs.** NN(`D1`) implies the assignment (proved); the converse is not written but is immediate on `R2_small` by scanning the `c_G <= 3` windows of the returned component (Sec. 2.4). The note's "with a correct NN the guaranteed radius is `D3`" is not the radius NN gives: Lemma 2.2 gives radius `D1`; `D3` is the radius of the one-representative-per-component rule. |
| 4 | Exact tails `p0`, `q`; `q <= p0`; the `L = 400` values | **PASS for the arithmetic.** `p0 = q = 4.09416714572055599... x 10^-15`, `q_old = 3.15960389585627847... x 10^-16`, ratio `12.95784940349620389...`, all exact. **The sharpness claim "`q = p0` exactly, the sup4 `q` was 12.95 times too small" is not established**: the sharp misassignment threshold is `tau - D1` (not `tau - 2 - D1`), and at `L = 400` its tail is exactly the sup4 `q` (Sec. 3.2). |
| 5 | Lemma 3.1 and the barrier's agreement display | **PASS.** `E[C(L-s,k)/C(L,k)] = (19/20)^k` and the union bound are correct. |
| 6 | Barrier's correctness display and Corollary 3.3 | **FAIL as stated.** `P(correct)` is at most `c_G t (19/20)^{L-tau}` with `c_G <= 3` on `R2_small`, not `t (19/20)^{L-tau}`; the factor `5315.24...` becomes `1771.74...` (still `> 1000`, not `> 5000`). The step `|S_i| > L - tau` is only argued heuristically, not proved. **PASS with repairs.** |
| 7 | Barrier's scope versus the sup4 route | **PASS with repairs.** The sup4 blocks have length `337 > L - tau = 273`, so the agreement display does apply (with `t = D1+1`). It bounds agreement, not correctness of sup4; the factor `c_G` is still required. |
| 8 | Trie DFS correctness (Lemma 4.3) | **PASS.** |
| 9 | Trie DFS work (Lemma 4.4) and the packet's worst-case `O(nL)` item | **PASS for Lemma 4.4** (`O(hL)` preprocessing, `O(L+V)` per read, `V <= h(L+1)`); **`V = O(L)` is OPEN**, so the packet's worst-case `O(nL)` assignment is **not delivered** (the note says PARTIAL, honestly). |
| 10 | Lemma 5.1 (structure of `A`) | **PASS** (with the Lemma 2.2 assignedness caveat, which does not affect the uses). |
| 11 | Lemma 5.2(1) (`rho <= 1/4`) | **FAIL as proved.** `h q <= 1/4` and `1-p0 >= 1/2` give only `rho <= 1/2`; the proof text uses exactly the step sup5 repair R-2 corrected. The claim is true: `h q <= 1/8` (from `h p0 <= 1/8`) gives `rho <= 1/4`. **PASS with repair.** |
| 12 | Lemma 5.2(2)-(5) | **PASS** given (1) and `p0 <= 1/2` (`||A^{-1}||_inf <= 8/3`, unbiasedness, Hoeffding, bias interval). |
| 13 | Lemma 5.3 (variance) | **FAIL.** The proof uses `c^T 1 = 1`, which is false (`A = [[3/4,1/8],[1/4,7/8]]` is column-stochastic and the first row of `A^{-1}` sums to `6/5`); this is the audited sup6 R-1/R-8 error. The bound is also about `3.5 x 10^7` times weaker than the repaired sup6 Lemma 2.1 at `h = Kguard`, `L = 400`. **PASS with repair: use the repaired sup6 Lemma 2.1.** |
| 14 | Lemma 5.4 (Bernstein) | **PASS.** |
| 15 | `(I_5)`/`(I_6)` forms | **PASS with repairs.** `t_P`, `t_T` match sup5 Sec. 8, and the `(I_6)` form matches sup6 Sec. 3. But `(I_5)` here omits sup5's `gamma`, so it is not "exactly the sup5 predicate"; and `v_G` is the weaker Lemma 5.3, not the repaired sup6 one. |
| 16 | The correction is at most `1.21 x 2^{-L/20}` | **PASS with repairs.** At `L = 400`, `h = Kguard` the exact ratio is `1.200441...`; the shipped verifier checks only this point. A finite scan `400 <= L <= 700` finds no larger ratio, but no proof is given (the scan is evidence only). |
| 17 | Imports at audited scopes | **PASS with repairs.** `Kguard` is cited to the wrong note/section (`long-read-branches-shared-verify-506.md` Sec. 1.4 does not contain it; the audited source is [r1-length-composite-506.md](r1-length-composite-506.md) Lemma 4.2). x8 Lemma 4.4(2)'s `rho` proof carries the same constant error. The sup5/sup6 status ("UNAUDITED, under repair") is stale. |
| 18 | The sup4-audit counterexamples, re-derived | **PASS with repairs.** `[A1]` and all the Hamming distances are exact. `[A2]`'s conclusion "assigned to the wrong component" is not realizable: `d(w,w0') = 125 < tau = 127`, so `w0'` lies in `w`'s component. |
| 19 | Consistency with the repaired sup5/sup6; what "replaces" is now redundant or conflicting | **PASS with repairs.** Most of Sec. 7 is now redundant or conflicting; exact table in Sec. 8. |
| 20 | The shipped verifier | **PASS with repairs.** It reproduces at 526 checks. Defects: `[H]` computes `sqrt(2 v Lambda)/n` instead of `sqrt(2 v Lambda/n)` (so it does not check `(I_6)`); `[H]` at `L = 401` uses `int(tau)` rather than `ceil(tau-2-D1)` for `q`; the docstring says `(1/20)^k`; `[G]` does not check the exact `5315.24...` it is cited for; `[C]` does not check `4 h q <= 1-p0`. |

Headline: **no published conclusion is refuted, but several exact claims are
not established as stated.** The reduction NN -> assignment, the trie
correctness, the first agreement bound, Lemma 5.1, the Bernstein tail, and the
qualitative "exact agreement cannot supply the `n`-scale mass" survive. The
sharpness of `q` (and hence `q = p0`), the exact factor `5315.24`, the
variance proof, the universal `1.21` factor, and the `[A2]` misassignment
interpretation need repair. The packet's worst-case `O(nL)` assignment is
open (`V = O(L)`), as the note itself says.

## 1. Method

Every numeric assertion below is recomputed in
[verify_506_r2_assign_audit.py](verify_506_r2_assign_audit.py) from the
definitions in the audited note, the repaired sup5/sup6 texts, and the
elementary facts. I use exact binomial sums as `Fraction`s, my own rational
interval bounds for `ln` (the `atanh` series with a geometric remainder and
`ln 2 = 2 atanh(1/3)`) and for square roots (`isqrt` at a fixed decimal
scale), and exact `int` comparisons of the form `fr^20 2^L <= 1` to decide
`fr <= 2^{-L/20}` without floating point. All Hamming-distance examples are
explicit words over a two-letter alphabet, a sub-case of DNA. Source facts
(audited imports), conjectures, finite computations and proofs are kept
distinct.

## 2. The reduction to near-neighbour search

### 2.1 Lemma 2.1: PASS

Let `Y` have underlying window `w`, `s = d(Y,w)`, and let `Y` be within `D`
of `w' in A_S`. Then `d(w,w') <= s + D < tau`, so `w` and `w'` are adjacent in
`G_tau` and hence in one component. Correct (lines 143-149).

### 2.2 Lemma 2.2: FAIL as stated

The procedure is assumed to return "the component of one such window" when
*some* window of `A_S` is within `D` of `Y`; nothing is assumed when none is.
Items (2) and (3) ignore that case:

* (2) says `s <= tau - D - 1` implies `G(Y) = comp(w)`. If `D < s`, `w`
  itself is not within `D` of `Y`, and there need be no window within `D`
  at all; the procedure may return an arbitrary component.
* (3) says `G(Y) != comp(w)` implies `s >= tau - D`; an unassigned read is
  a counterexample, or the same arbitrary return.

Exact counterexample (verifier `[E]`): `w = 00000`, `w' = 11111`,
`tau = 5`, `D = 1`, `Y = 11000`. Then `d(w,w') = 5 = tau`,
`d(Y,w) = 2`, `d(Y,w') = 3 > D`, so no window is within `D` of `Y`. A
procedure that returns the component of `w'` in that case satisfies the
stated property vacuously, but `s = 2 <= tau - D - 1 = 3` while
`G(Y) != comp(w)` (refuting (2)), and `s = 2 < tau - D = 4` (refuting (3)).
With "if `G(Y)` is assigned" added, the proof of (2) is Lemma 2.1 with
`s + D <= tau - 1 < tau`, and (3) is its contrapositive.

### 2.3 The radius: `D1` for NN, `D3` for representatives

With `D = D1`, Lemma 2.2(2) gives the guaranteed radius
`tau - D1 - 1 >= D1` (since `2 D1 <= tau - 1`), i.e. **every read with at
most `D1` substitutions is assigned correctly by all-window NN(`D1`)**. The
note says this itself on lines 163-165, but the headline (lines 19, 26, 56,
167-168) and the packet summary say "with a correct NN the guaranteed radius
is `D3 = D1 - 2`". `D3` is the radius of the **one-representative-per-component**
rule (lines 165-169 and sup5 Sec. 5), where `d(w,w0(G)) <= 2` costs two
substitutions. Algorithm 4.2 is all-window, so its guaranteed radius is
`D1`. The tails `p0 = P(Bin > D3)` are the correct (conservative) failure
bounds for the representative rule; for all-window NN the failure event
needs `s >= D1 + 1`, so `p0` is an over-estimate there.

### 2.4 Both directions

NN(`D`) -> assignment is proved (Lemma 2.1). The converse needed for the word
"exactly" is not written, but it is immediate on `R2_small`: given a
procedure as in Lemma 2.2, scan the at most `c_G <= 3` windows of the
returned component and test `d(Y,w') <= D` (`O(L)` per read). If a window of
`N_D(Y)` exists, the procedure's component contains one and the scan finds
it; if none exists, the scan correctly returns nothing whatever component
the procedure returned. So the equivalence holds for the trie DFS and for
any procedure with the Lemma 2.2 property, and the note's "exactly" is
justified with this one-line argument added.

## 3. Radius, tails and the misassignment threshold

### 3.1 The exact numbers: PASS

At `L = 400`: `tau = 127`, `D1 = 63`, `D3 = 61`,
`tau - 2 - D1 = 62`, and exactly

```
p0 = q = 4.09416714572055599048... x 10^-15,
q_old = 3.15960389585627847062... x 10^-16,
p0/q_old = 12.957849403496203892...
```

(the note's `4.094167145720556`, `3.159603895856278` and `12.957849403496203`
are the correctly rounded/truncated prefixes). `q <= p0` holds because
`tau - 2 - D1 > D3`.

### 3.2 The threshold: the counterexample is not realizable

The audited note (Sec. 2.2 and Sec. 6 item 2) repeats the sup4 audit's
counterexample:

```
w0' = 0^400,  Y = 1^63 0^337,  w0 = 1^127 0^273,  w = 1^63 0^2 1^62 0^273,
d(Y,w0') = 63 = D1,  d(w0,w0') = 127 = tau,  d(w,w0) = 2,  d(Y,w) = 62,
```

and concludes that `Y` is "assigned to the wrong component". The distances
are right, but `d(w,w0') = 125 < tau = 127`: `w` and `w0'` are directly
adjacent in `G_tau`, hence `w0'` is in `w`'s component (`w0` is too, at
distance 2). So the block match with `w0'` is a match inside `G`, and there
is no misassignment.

The sharp threshold for the representative rule compares `w` directly with
`w0(G')`, not `w0(G)` with `w0(G')`: if `Y` is assigned to `G' != G`, then
`d(Y,w0(G')) <= D1` and `d(w,w0(G')) >= tau` (pairwise separation of
components), so `s = d(Y,w) >= tau - D1`. The `+2` is only needed if one
routes through `w0(G)`. The audited note's own Lemma 2.2(3), applied with
`D = D1` to the representative window `w0(G')` (which is a window within
`D1` of `Y`), already gives exactly `s >= tau - D1`: the sharp tail is
derived inside the note and is then not used. At `L = 400`,
`tau - D1 = 64`, so a misassignment needs at least 64 substitutions, and
`P(Bin >= 64) = q_old`. On small exhaustive instances
(`L = 6, tau = 3`; `L = 8, tau = 4,5`) the minimum `s` over all
cross-representative assignments is exactly `tau - D1`, never
`tau - 2 - D1` (verifier `[M]`).

Consequences. `q = P(Bin >= ceil(tau - 2 - D1))` is a **valid** upper bound
(the note's claim is not false), but it is not "the corrected" tail and
`q = p0` is not a sharpness statement. The sup4 `q = P(Bin >= ceil(tau/2))`
is valid for every `L`, because `ceil(tau/2) <= ceil(tau - D1)`. The note's
"the sup4 `q` was 12.95 times too small" should read "the sup4 `q` equals
the sharp tail at `L = 400`; the note's `q` is a looser, conservative
choice". Since `q` only enters as `O_{ji} <= q`, nothing downstream breaks.

### 3.3 Constants

`p0 <= exp(-L D(a||1/20))` with `a = (D3+1)/L >= 61/400` and
`D(61/400||1/20) > 7/100` is correct (the note writes `49/1000`, weaker but
true; its verifier checks `7/100`). The coarse bound
`h p0 <= 3L 2^{L/25} e^{-7L/100} <= 1/8` for `L >= 400` is proved in the
verifier `[H]` (the note's text says `h p0 <= 1/4`, but its verifier checks
`1/8`; `1/8` is what the `rho` proof needs).

## 4. The exact-agreement barrier

### 4.1 Lemma 3.1 and the agreement display: PASS

Given `s`, the mismatch set is a uniform `s`-subset, so
`P(Y|_S = w|_S | s) = C(L-s,k)/C(L,k)`, whose average is the probability
that no position of `S` is substituted, `(19/20)^k`. The union bound over
`t` sets gives the first display. Correct.

### 4.2 The correctness display and Corollary 3.3: FAIL as stated

Two independent gaps.

1. **The component factor.** "Correct assignment" means assigning to the
   read's component `G`. The scheme's certificate is agreement with *some*
   stored window `w'` of `G`, and `G` can have `c_G <= 3` windows on
   `R2_small` (diameter `<= 2`). For `w' != w`, a differing position of `S`
   has agreement probability `(1/20)(1/3) = 1/60 <= 19/20`, so
   `P(Y|_S = w'|_S) <= (19/20)^{|S|}` still holds, but the union is over
   `c_G` windows as well:

   ```
   P(correct assignment) <= c_G t (19/20)^{min_i |S_i|}.
   ```

   At `L = 400`, `h = 480`, `u = 3`, `eta = 1/8`, `t = D1+1 = 64`,
   `n = 30000 h^4 u/L`, `Delta = 1/(2h^2)`, the mass factor is
   `5315.242285973...` with `c_G = 1` and `1771.747428657...` with
   `c_G = 3` (verifier `[K]`). **[Both factors are later WITHDRAWN as not
   proved by `r2-route2-audit-506.md` (`9584c38c`): an operator-norm bound
   does not lower-bound the realised mass error; anti-concentration is
   missing.]** The note's `> 5000` is therefore only true
   under `c_G = 1`; `> 1000` survives the honest `c_G <= 3`. Without
   `R2_small`, `c_G` can be as large as `h` and the barrier is correspondingly
   weaker.
2. **The step `|S_i| > L - tau`.** If `|S| <= L - tau`, two windows agreeing
   on `S` may differ in `L - |S| >= tau` positions, but the note does not
   exhibit a truth of the class in which such a pair lies in *different*
   components; that is what correctness on every truth would need. On
   `R2_small` (diameter `<= 2`) any pair at distance `>= tau > 2` is
   automatically in different components, but the existence of the pair as
   windows of a `C_506` truth with singleton own-length `L`-spectrum is not
   proved. This is a genuine unproved step, not a false statement. It could
   be repaired by an explicit construction, or by restricting the theorem to
   `|S| > L - tau` as a hypothesis.

Corollary 3.3 also inherits both gaps: `||A e_G||_inf <= max(c_G t (...), q)`
and `1-p0 <= A_GG <= c_G t (19/20)^{L-tau}`. The statement "the mass term of
`(I_5)` is at least ..." is loose: `(I_5)`'s `E_mass` is the fixed
`(8/3) sqrt(...)`; what is proved is that the true `||A^{-1}||_inf` is at
least `1/max(a,q)`, so the fixed `8/3` bound is invalid under exact
agreement. The conclusion (the true error exceeds `Delta`) is right.

### 4.3 Scope versus the sup4 route: PASS with repairs

The sup4 block length is `L - D1 = 337 > L - tau = 273` at `L = 400` (and
`L - D1 > L - tau` iff `tau > D1`, always). So every sup4 certificate set
satisfies the barrier's size condition, and the agreement display applies
with `t = D1 + 1 = 64`. Two caveats: (i) the second display's hypothesis
"correct on every truth" is not established for sup4 (its Lemma 2.2(1) is
false, as `[A1]` shows: a read with `s = 1 <= D3` can be unassigned); (ii)
the factor `c_G` is still needed, so the barrier covers the sup4 route only
with `c_G <= 3`. For `sup4` the actual per-set agreement probability is
`(19/20)^{L-D1}`, much smaller than `(19/20)^{L-tau}`, so the barrier is a
valid but loose cover.

### 4.4 Projection trade-off: PASS

For a fixed `S` of size `k` and `w'` in another component,
`P(S subset of the agreement set) = C(L-tau,k)/C(L,k) = C(L-k,tau)/C(L,tau)
<= ((L-k)/L)^tau` (the middle identity is exact; the last inequality is the
product form). The expected false-candidate count is at most
`h(1-k/L)^tau`. At `L = 400`, `h = Kguard`, `k* = 51`; at `L = 1000`,
`k* = 103`; `(19/20)^{51} = 0.073097... < 1/10` and
`(19/20)^{103} = 0.005076... < 1/10` (verifier `[D]`). This is a heuristic
trade-off, so labelled.

## 5. The trie near-neighbour search

* **Correctness (Lemma 4.3): PASS.** The DFS explores exactly the prefixes
  within budget `D1`; a terminal is reached exactly for `d(w,Y) <= D1`.
  Early stopping is safe because any two found windows are within `2D1 <
  tau` of each other (triangle inequality; the note cites Lemma 2.1, which
  is not needed for this).
* **Work (Lemma 4.4): PASS.** `V <= sum_{w} #{p : d(w[0..p),Y[0..p)) <= D1}
  <= h(L+1)` by charging each visited node to `(w,p)` (distinct nodes at one
  depth have distinct prefixes). `hL <= nL` under the guards: `h <= Bcap`,
  `Bcap^4 <= nL/(30000u)` gives `Bcap <= (nL)^{1/4}`, and `L <= n` gives
  `Bcap L <= L(nL)^{1/4} <= nL`.
* **The packet's `O(nL)` item: FAIL (open).** The worst case of `V` is
  `O(hL)`, and `hL <= nL` only bounds preprocessing; `n V_max` is
  `O(n^2 L)` in the worst case. `V = O(L)` is open (Question 4.6), and the
  note says so (PARTIAL). The verifier's shared-prefix family (`V >= h+4` at
  `h = 8`, `L = 8`) is reproduced in `[F]`; it is evidence only.
* **Exact-match implementation (Sec. 4.4): PASS with a work caveat.** The
  suffix-automaton plus offline radix-join argument is plausible and
  deterministic `O(nL)` word-RAM; the note gives no verifier for it. Its
  success bound again needs `t c_G`.
* **Sec. 4.5: PASS.** `N_{D1}(Y)` is nonempty with probability
  `>= 1 - P(s > D3) = 1 - p0` because `D3 <= D1`; `p0 < 10^-14` at
  `L = 400` is `4.09 x 10^-15`.

## 6. The mass interface

### 6.1 Lemma 5.1: PASS

`A = D + O`, `D_{jj} >= 1-p0`: for `s <= D3` the read is assigned to its
component, so failure implies `s > D3`. `O_{ji} <= q`: assignment to
`j != i` implies a misassignment, and `s` is at least the threshold
(`tau-D1`, or the conservative `tau-2-D1`). Column sums are at most 1
because unassigned reads contribute nothing.

### 6.2 Lemma 5.2(1): FAIL as proved

Line 401 says "(1) `h q <= h p0 <= 1/4` and `1-p0 >= 1/2`", which gives
`rho <= 1/2`, not `1/4`. This is exactly the error corrected in sup5 repair
R-2 (its Lemma 6.1(2) states explicitly that `h q <= 1/4` and
`1-p0 >= 1/2` give only `rho <= 1/2`). The claim is true with the right
constant: `h p0 <= 1/8` (Sec. 3.3) gives `h q <= 1/8` and
`rho <= (1/8)/(1/2) = 1/4`. The verifier `[G]` checks `rho <= 1/4`
numerically at three `L` but not the inequality `4 h q <= 1-p0` that proves
it.

### 6.3 Lemma 5.2(2)-(5): PASS given (1)

`||A^{-1}||_inf <= (1/(1-rho))/(1-p0) <= (4/3)*2 = 8/3`; the unbiasedness,
the Hoeffding union and the bias interval
`[-(p0 theta_G)/(1-p0), (q(1-theta_G)+p0 theta_G)/(1-p0)]` are correct.

### 6.4 Lemma 5.3: FAIL

The proof asserts "`c^T A = e_G^T` and `1^T A = 1^T` give `c^T 1 = 1`". The
second fact gives column sums of `A^{-1}`, not row sums; the counterexample
`A = [[3/4,1/8],[1/4,7/8]]` (column-stochastic) has
`A^{-1} = [[7/5,-1/5],[-2/5,6/5]]`, first row sum `6/5` (verifier `[G]`).
This is the audited sup6 R-1/R-8 error. The displayed constant
`2p0+(32/3)hq+(16hq/3)^2` is much weaker than the repaired sup6 bound
`4p0+4q+8q^2+8p0q+4p0^2 <= 2^{-L/20}`: at `L = 400`, `h = 480` the two
corrections are `2.097 x 10^-11` versus `3.275 x 10^-14` (ratio `640.25`),
and at `h = Kguard` the ratio is `3.495 x 10^7`. The repaired sup6 proof is
self-contained and should be imported instead.

### 6.5 Lemma 5.4: PASS

`|theta_hat_G - theta_G|` is a sum of `n` independent centred variables
bounded by `||c||_inf + theta_G <= 11/3` with variance at most `v_G`.
Bernstein with `M = 11/3` gives the exponent
`n t^2/(2v + (22/9)t)`; the displayed `t` solves the quadratic, and the union
over `h` components gives `eta`.

### 6.6 `(I_5)`/`(I_6)` forms

`t_P` and `t_T` match sup5 Sec. 8 exactly. `(I_6)` matches sup6 Sec. 3's
form. But `(I_5)` here omits the additive `gamma` of sup5's `(I_5)`
(`4 h q/((1-p0)M_G) + 16 h ln(8/2^{-u})/(n M_G)`), so it is not "exactly the
sup5 predicate"; and `v_G` is the weaker Lemma 5.3. At the exact recorded
failing instance `(L,h,M_G) = (1000,1200,2)` and at the failing grid row
`(4000,4800,2)` the mass term alone already exceeds `Delta`, so dropping
`gamma` cannot flip a FAIL to HOLD (verifier `[N]`); at the holding rows
dropping it only makes the predicate easier.

### 6.7 The `1.21` factor

At `L = 400`, `h = Kguard`, the exact ratio of the Lemma 5.3 correction to
`2^{-L/20}` is `1.200441...`, so the `1.21` bound holds there (the note's
`1.2004...` is right). The verifier checks only this point. My scan
`400 <= L <= 700` finds no larger ratio (evidence only); no monotonicity
proof is given. If the claim is meant only at `L = 400`, it should say so;
if it is universal, it is unproved.

## 7. Imports and their scopes

* **`Kguard` and `h < K <= Kguard`: WRONG SOURCE.**
  `long-read-branches-shared-verify-506.md` Sec. 1.4 does not contain
  `Kguard` (it defines `W_band`, `H_gamma3`, `R2_open`, `W_R1`). The audited
  source is [r1-length-composite-506.md](r1-length-composite-506.md)
  Lemma 4.2 (`K <= Kguard`, audited PASS): `sqrt(V) <= 1027/1000`,
  `(1027/1000)^25 <= 2`. I recheck both integer inequalities in `[L]`.
* **x8 Lemma 4.4: USED AT A DEFECTIVE SCOPE.** The note says the `h q <= 1/4`
  input is audited Lemma 4.2(3) and that it re-derives it with the corrected
  `q`. But x8 Lemma 4.4(2)'s own proof (`h q <= 1/4` and `1-p0 >= 1/2`) has
  the same constant error, and the assign note's Lemma 5.2 repeats it. The
  corrected input is `4 h q <= 1-p0` (sup5 R-2).
* **sup4 note and audit: CORRECT, with a caveat.** The sup4 note is
  UNAUDITED and its Lemma 2.2(1) is false (`[A1]`). The audit
  `1e9206ed` is independent, and the note imports nothing from sup4. The
  caveat is that the audit's `[A2]` misassignment reading is not realizable
  (Sec. 3.2), so "the assignment lemmas are false" should be narrowed to
  the existence half.
* **sup5/sup6 status: STALE.** They are no longer "UNAUDITED, under repair":
  they are audited and repaired on `origin/optimal-noisy` at `60d4e40d`.
* **Definitions: minor attribution nits.** `R2_small` is defined in
  sup5/sup6 Sec. 1.2 (not sup3 Sec. 1.1, which has `R2_tri^m`);
  `H_gamma3` is in `r2-low-distance-next-506.md` Sec. 3.1 (not 3.4-3.5);
  `R2_open` is in `long-read-branches-shared-verify-506.md` Sec. 1.4.
* **`X5(2)`, the log bounds and sup3's setting: PASS.** `C_0 c_B = 30000`
  (`1575000000/52500`), `ln 2 in [2/3,7/10]` (my interval bounds confirm),
  and the sup3 definitions are the audited ones.

## 8. Consistency with the repaired sup5/sup6: what "replaces" is now redundant or conflicting

The note's Sec. 7 was written against `r2-sup5-506.md` and `r2-sup6-506.md`
on `origin/research/506-s50-sup6-20261213` before the sup5/sup6 audit. At
`origin/optimal-noisy` `60d4e40d` the relevant texts are:

* sup5: `q = P(Bin >= ceil(tau-2-D1))` at line 322; threshold `tau-2-D1`
  at 313; `p0 < 1/4`, `h q <= 2^{-L/20}` and the R-2 proof of `rho <= 1/4`
  at 328-332 and 357-364; `(I_5)` with `gamma` at 504-510; `R-7` mass-stage
  caveat at 389-413 and 572-576.
* sup6: Lemma 2.1 at 147-184 with correction
  `4p0+4q+8q^2+8p0q+4p0^2 <= 2^{-L/20}`; `(I_6)` at 218-228; Table 3.1 at
  299-315. (Line 143 still displays the old `q = P(Bin >= ceil(tau/2))`, a
  residual inconsistency inside sup6 itself; its verifier Block B at 540
  and Lemma 2.1 use the corrected `q`.)

| Audited note's "replaces" statement | Status against `60d4e40d` |
|---|---|
| sup5 Sec. 5 tail display `q = P(Bin >= ceil(tau/2))` is replaced | **Redundant.** sup5 line 322 already has the corrected `q`. The new exact observation is only `q = p0` at `L = 400` (which sup5 does not state). |
| "Lemma 5.2(1) and the `tau/2` threshold do not survive: the threshold is `tau-2-D1`" | **Redundant and misleading.** sup5 already uses `tau-2-D1` (line 313). Moreover the sharp threshold is `tau-D1` and the `tau/2` threshold is valid; the A2 counterexample is not realizable (Sec. 3.2). |
| sup5 Lemma 5.3's `O(nL)` claim is reduced to Question 4.6 | **Conflicting.** sup5 Lemma 5.3 is the block-dictionary work bound, proved for the combinatorial stages; the NN trie is a different assignment. The mass-stage bounded-word caveat is sup5 R-7 (`O(nL^2)` bit operations, `O(nL)` word only under the unverified Neumann accounting). |
| sup5 Lemma 6.1's `D_{jj} >= 1-p0`, `O_{ji} <= q`, `rho <= 1/4` are now Lemma 5.1/5.2 | **Redundant, and a regression for `rho`.** sup5 Lemma 6.1 already has them, with the correct R-2 proof; the assign note's Lemma 5.2 repeats the pre-repair error. |
| sup6 Sec. 2 inputs `p0`, `q = P(Bin >= ceil(tau/2))` are replaced | **Partly redundant.** sup6 line 143 still shows the old `q`, but its verifier Block B and Lemma 2.1 use the corrected one; the statement is already repaired in substance. |
| sup6 Lemma 2.1's correction `2^{-L/20}` is replaced by `2p0+(32/3)hq+(16hq/3)^2` | **Conflicting.** sup6 has already replaced it by the sharper `4p0+4q+8q^2+8p0q+4p0^2`; the assign note's is weaker and its proof is invalid (Sec. 6.4). |
| `(I_5)` is unchanged as a predicate if NN(`D1`) is solved | **Conflicting.** Repaired sup5's `(I_5)` includes `gamma`; the assign note's omits it. |
| `(I_6)` changes in its correction term, no grid verdict changes | **Redundant/conflicting.** sup6 already changed it; no verdict changes is true (my `[I]` reproduces all Table 3.1 rows for pair and triple with the old, the repaired sup6 and the assign corrections), but the assign predicate is not the repaired one. |
| `(DET)`, `(MAR)`, the guard and `R2_big` are untouched | **Consistent** (sup5's R-7 mass-stage work caveat is the one thing the note should also carry). |

## 9. The shipped verifier

It reproduces: `python3 docs/research/verify_506_r2_assign.py` prints
`all checks passed: 526` (my run, 2.3 s), with no floating point and no
randomness in its assertions. Defects:

1. **[H] does not check `(I_6)`.** It computes
   `sqrt(2 v Lambda)/n` instead of `sqrt(2 v Lambda/n)` (line 496:
   `sqrt_bounds(2 * vnum * Lam)[1] / n`). Since `n` is huge, the checked
   value is smaller than the true mass term by a factor about
   `sqrt(n) >= 10^6` at `(400,480,2)` (verifier `[I]`). With the correct
   square root, all the rows still hold for the old, the repaired sup6 and
   the assign corrections, both pair and triple (verifier `[I]`), so the
   verdict survives but was not actually established by the shipped check.
2. **`q` uses `int(tau)` instead of `ceil(tau-2-D1)`** in `[H]` (the row
   loop; at `L = 401`, `tau = 127.32`, `ceil(tau-2-D1) = 63` but
   `int(tau)-2-D1 = 62`, so the tail is underestimated). The same formula
   in `[C]` and `[G]` is only evaluated at `L = 400, 1000, 4000`, where
   `tau` is an integer, so it is safe there but not off the 25-grid. The
   note's own definition uses `ceil`. Fix:
   `ceil_f(tau_of(Lc) - 2 - D1_of(Lc))`.
3. **Docstring:** it says the identity is `(1/20)^k`; it is `(19/20)^k`
   (line 14 versus line 238).
4. **[G] does not check the exact factor `5315.24...`** that the note cites
   it for; it checks only `> 1000 Delta`.
5. **[C] does not check `4 h q <= 1-p0` or even `h q <= 1/8`**, the
   inequalities the `rho` proof needs; it checks `h q <= 1/4`.
6. **[B]'s "uniqueness threshold"** checks only `tau(400) = 127` and
   `L - tau = 273`; it does not check the claimed necessity.
7. **[A2]** encodes the non-realizable misassignment reading (Sec. 3.2).

My independent verifier has 1089 checks covering the corrected versions,
the exact factors, the counterexamples, the exhaustive trie test, and the
`(I_6)` rows with the correct square root.

## 10. What is proved, imported, finite, open

**Proved here (new in this audit).**
* Lemma 2.2 needs the assignedness hypothesis; exact counterexample.
* The representative misassignment threshold is `tau-D1` (sharp), not
  `tau-2-D1`; the A2 example is not realizable (`d(w,w0') = 125 < tau`).
* The barrier's correctness bound carries `c_G <= 3`; the exact factor at
  `(400,480)` is `1771.74...` with `c_G = 3`.
* `c^T 1 = 1` is false; the assign variance proof repeats the audited sup6
  error.
* The `[H]` square-root defect.

**Imported (audited scopes).** sup3's setting and repaired definitions;
`Kguard` from [r1-length-composite-506.md](r1-length-composite-506.md)
Lemma 4.2; `X5(2)` from [composition3-promise-506.md](composition3-promise-506.md);
x8 Lemmas 4.2-4.4 (with the R-2 caveat); the log bounds from
[r2-gamma-band-506.md](r2-gamma-band-506.md); repaired sup5 Lemma 6.1 and
repaired sup6 Lemma 2.1 from `origin/optimal-noisy` `60d4e40d`.

**Finite computations (evidence only).** The shipped verifier's 526 checks;
my 1089 checks; the exhaustive small-instance threshold test; the
`1.21`-factor scan up to `L = 700`; the `(I_6)` table rows.

**Open.** `V = O(L)` (Question 4.6); the realizability of a bad DFS family in
`C_506`; the `|S| > L-tau` construction for the barrier; whether the
all-window `p0` can be used instead of the conservative representative `p0`;
`(SUP')` on all of `R2_open`; `(PSOUND)`; `X8'`; milestone 2.

## Ledger

* **Question.** Is the R2 all-read assignment exactly Hamming NN at radius
  `D1`, are the tails `p0`, `q` and the exact-agreement barrier right, is
  the trie DFS a correct `O(hL + n(L+V))` assignment, are the mass-interface
  constants valid, and is the note consistent with the repaired sup5/sup6?
* **Result.** NN(`D1`) implies the assignment (Lemma 2.1), and all-window
  NN guarantees radius `D1` (not `D3`, which is the representative radius).
  Lemma 2.2 needs the assignedness hypothesis. The note's `q` is a valid but
  non-sharp bound; the sharp threshold is `tau-D1`, whose tail at `L = 400`
  is the sup4 `q = 3.1596... x 10^-16`, not the note's `p0 = q =
  4.0941... x 10^-15`. The agreement barrier is correct; the correctness
  bound and Corollary 3.3 need the `c_G <= 3` factor, which turns the
  `5315.24` mass factor into `1771.74` (still an obstruction, no longer
  `> 5000`) **[both factors later WITHDRAWN by
  `r2-route2-audit-506.md` `9584c38c`]**, and the `|S| > L-tau` step is
  unproved. The trie DFS is correct
  with `O(hL)` preprocessing and `O(L+V)` per read; `V = O(L)` is open, so
  the packet's worst-case `O(nL)` is not delivered. The mass structure
  (Lemma 5.1), Bernstein tail (Lemma 5.4) and `t_P/t_T` are correct;
  Lemma 5.2(1)'s proof and Lemma 5.3 are invalid as written and should be
  replaced by sup5 R-2 and repaired sup6 Lemma 2.1. Most of the note's
  "replaces" statements are now redundant or conflicting with the repaired
  sup5/sup6 (Sec. 8).
* **Epistemic class.** Independent audit with proved repairs and exact
  finite computations; the audited note is partly proved, partly finite
  evidence, with named open questions. No Lean, no lower bound, no
  milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `L >= 400`; `u >= 3`; `S in R2_small` where `c_G <= 3` and diameter `<= 2`
  are used; the definitions of the audited note Sec. 1.
* **Evidence.** `r2-assign-506.md` and `verify_506_r2_assign.py` at
  `67d87dee`; repaired sup5/sup6 at `60d4e40d`; sup4 audit at `1e9206ed`;
  [x8-route-506.md](x8-route-506.md) and
  [x8-route-audit-506.md](x8-route-audit-506.md);
  [verify_506_r2_assign_audit.py](verify_506_r2_assign_audit.py) (1089 exact
  checks).
* **Failed approaches.** The A2 "wrong component" counterexample (not
  realizable: `w0'` is within `tau` of `w`); the `h q <= 1/4` route to
  `rho <= 1/4` (needs `1/8`); the row-sum identity `c^T 1 = 1`; the `[H]`
  check without `sqrt(n)`; treating the conservative `q` as the corrected
  tail.
* **Recommended next packet.** (i) Prove or refute `V = O(L)` for
  `tau`-separated window sets (Question 4.6), and give the exact transition
  matrix for the trie assignment. (ii) Prove the barrier's `|S| > L-tau`
  step by constructing a `C_506` truth with two cross-component windows
  agreeing on `S`, or state it as a hypothesis. (iii) Replace Lemma 5.3 by
  the repaired sup6 Lemma 2.1 and re-run the `(I_6)` grid. (iv) Reconcile
  the note's Sec. 7 with sup5/sup6 at `60d4e40d` and repair the shipped
  verifier's `[H]`, `q` and docstring.
* **Branch and commit.** `research/506-s50-assignaudit-20261213`, based on
  `origin/research/506-s50-assign-20261213` (`67d87dee`); this note and
  `verify_506_r2_assign_audit.py` are committed on it (signed), not merged.
