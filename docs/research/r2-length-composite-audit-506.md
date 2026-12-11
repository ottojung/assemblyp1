# Independent audit of the R2 length-and-composite note (`r2-length-composite-506.md`) (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-r2laudit-20261211`. The auditor wrote neither the audited
note nor its verifier. The audited objects are
`docs/research/r2-length-composite-506.md` and
`docs/research/verify_506_r2_length_composite.py` fetched from
`origin/research/506-s49-r2len-20261211` at `932b3f8`; the audited branch was
not edited. Context was read on `origin/optimal-noisy` at `66928c1`:
[composition3-promise-506.md](composition3-promise-506.md) (Definition P,
Definition V/`VERIFY_u`, `X8'`, `X5(2)`, `X5(3)`, `X2'(c)`) with
[its audit](composition3-audit-506.md),
[r2-composite-check-506.md](r2-composite-check-506.md) with
[its audit](r2-composite-check-audit-506.md),
[regime-r2-promise-check-506.md](regime-r2-promise-check-506.md) with
[its audit](regime-r2-promise-check-audit-506.md),
[middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
with [its audit](middle-band-certified-audit-506.md) (Definition P,
score-test failures),
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
(Theorem 3.7, `Clust`) with [its audit](middle-band3-audit-506.md),
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) Sec. 7
(`X5(2)`, `c_B = 1/52500`) and
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) (`X5(3)`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This audit settles no milestone, supplies no estimator, proves no general
lower bound and makes no Lean claim.

Companion finite verifier:
[`verify_506_r2_length_composite_audit.py`](verify_506_r2_length_composite_audit.py)
(standard library only; independent re-implementation importing neither the
audited verifier nor any shipped verifier; exact `Fraction`/integer
arithmetic with series brackets for `ln 2` and `e`).

## 0. Verdicts

| # | Packet claim | Verdict |
|---|---|---|
| 1a | Deterministic cap `|g| <= Bcap(n,L,u)`, `|g| <= Kguard(L)` for every output of `B*`; `B <= Bcap` under `n >= C0 N*`, `C0 = 10^8`, `c_B = 1/52500` | **PASS with a stated arithmetic repair** (Sec. 1): the guard argument is correct; the displayed factor `(40000/21)B^4` drops the `/1000` (correct factor `40/21`), the conclusion is unchanged. |
| 1b | `K <= Kguard(L)` for `L >= 400` | **PASS** (Sec. 1). |
| 1c | (LEN) for the original decoder `E` off `W_band` left open | **PASS** as a status claim: neither proved nor refuted in the audited note, and the note does not silently close it (Sec. 1). |
| 2a | `delta`-sequence Lemma 5.1 (`|delta_{z+1}-delta_z|<=1`, increment, `sum delta_z >= L`) | **PASS** (Sec. 2.1), all rival lengths. |
| 2b | Lemma 5.2(a) lower bound on `e(v_x)` | **Statement PASS with a stated repair; proof as written FAIL**: the Hoeffding exponent is too strong by a factor 4 (Sec. 2.2). The bound `2^{-L/3}` follows by the note's own Markov-mgf argument at `delta=0`. |
| 2c | Lemma 5.2(b)(c) per-window means, `eps_L <= 1/50` | **PASS** (Sec. 2.2). |
| 2d | Lemma 5.3 (TV) and Theorem 5.4: `E_S[d_g]-E_g[d_g] >= delta-bar/4 >= L/(4|S|)` for every rival `S` | **PASS** conditional on the 2b repair (Sec. 2.3). Scope: `WinSep` candidate `g` with `J<=Kguard`, any class truth `S` not a rotation of `g`, any `|S|>=L`. |
| 3a | Branch-coupled test is worst-case `O(nL)` with cap `m'<=n_b/U` | **PASS with stated repairs** (Sec. 3.1): parameters must be computed once (not per block), the per-block cycle/class checks and the one-time `K` charge must be counted, and simulated-read coin generation needs a bounded-time specification (repair given). |
| 3b | Exact integer precision of the purity test | **PASS** (Sec. 3.2), with the `WinSep` threshold spelled in integer form. |
| 3c | Concentration (Bernstein/Hoeffding/Efron-Stein) and error budget `1/22+1/256<=1/20`, completeness `1/48+3/256<=1/24`, Chernoff majority | **PASS** (Sec. 3.3): one-sided forms are what is applied; a two-sided factor 2 is also absorbed by the crude allowances. |
| 3d | `VERIFY_u` recomputes the winning block in `O(nL)` | **PASS with stated repairs** (Sec. 3.4): exact certificate field lengths must be checked before entry loops, plurality means max-count (seeds are not in the certificate), header integers saturate. |
| 4a | (P-complete) on `W_band` at `N_q=ceil(1536 B^4(u+1)/L)`, `c_q=215040000` | **PASS with stated repairs** (Sec. 4.1): floor chain and the `m'`-guard chain need the missing-`L`/min-term clarifications; the imported `Clust` scope is respected (`t0=3`, `nb=u+1`, repaired aggregation, not Lemma 3.8 as originally stated). |
| 4b | (P-sound) for every class truth at `n>=C0 N*`, including truths outside `W_band` and truths longer than `Bcap` | **PASS in the Definition P scope; FAIL outside it** (Sec. 4.2): the proof covers every `S` with `|S|<=B` (any length, any separation) because then `|S|<=B<=Bcap` under the promise. No claim for `|S|>B` is made or possible (Theorem 3.3'); the note does not make one. |
| 4c | Internal `u+1`, `VERIFY_u` reconciliation, factor 5, `L<400` abstain | `L<400` guard **PASS**; reconciliation **PASS**; factor-5 paragraph **PASS with a stated repair** (Sec. 4.3): the direct interface-`u` proof needs no `X2'(c)` conversion, and the sentence "`C0=5 C0^{int}` absorbed by `10^8`" is wrong if read as an internal-exponent quoting (it would need `C0>=262500000`); corrected statement given. |
| 5 | What is discharged of `X8'` | **PASS** for the verified form on `W_band` (`L>=400`, `WinSep`) only; full `X8'` on `{6L/5<=h<K}` **NOT PROVED**, exactly as the audited note states (Sec. 5). |

Headline: **the promise-certified branch `B*` on `W_band` stands after the
repairs above.** The load-bearing new mathematics — the deterministic caps,
the gap lemma for `WinSep` candidates against arbitrary rival lengths, and
the branch-coupled nearest-distance test with Monte Carlo reference — is
correct. Three proof steps as written are wrong or mis-stated (Hoeffding
factor in Lemma 5.2(a), the `/1000` slip in Lemma 4.1, the exponent typo in
the Sec. 7.3 work bound, and the factor-5 narrative in Sec. 7.1); each has a
repair inside the note's own machinery that leaves every constant unchanged.
The branch is *not* a generic self-check, does not prove the original
uncoupled (COMP), does not discharge `X8'` on the residual band, and is
sound only in the Definition P promise scope.

## 1. Length guards (packet item 1)

Definitions (audited Sec. 3.1): `u>=3` is the interface exponent,

```
Bcap(n,L,u) = max{ L, max{ b>=0 integer : 1000*b^4*u <= nL } },
Kguard(L)   = L * 2^{ceil(L/25)} + L.
```

### 1.1 Deterministic cap

Every word `B*` can return is a successful block word, and step 2 of each
block requires `ceil(6L/5) <= J <= Bcap`, `J <= Kguard`. The returned word is
the canonical form of such a block word (strict majority of successful
blocks), so `|g| = J` obeys both caps with probability `1`, for every input,
before any statistics. **That half of Lemma (LEN*) is PASS as stated.**

Under the promise `n >= C0 N*(B,L,2^-u)`, `C0 = 10^8`:

* `B = L`: `Bcap >= L = B` by the `max`.
* `B > L`: `X5(2)` at `t=u` gives `N* >= c_B B^4 u/L` with
  `c_B = 1/52500` (the derivation `(ln2)/(684 v5)`, `v5=45472/855`, reduced to
  `ln2 >= 45472/65625`; rechecked in my verifier). Hence

  ```
  nL/(1000u) >= C0 * c_B * B^4 / 1000 = (40/21) B^4 >= B^4,
  ```

  so `B` itself satisfies `1000 B^4 u <= nL` and `B <= Bcap`.

The audited proof writes `nL/(1000u) >= (C0 c_B/1000) B^4 = (40000/21) B^4`.
The last equality drops the `/1000`: `C0 c_B = 40000/21`, so
`C0 c_B/1000 = 40/21`. The needed consequence `40/21 >= 1` (equivalently
`C0 >= 1000/c_B = 52500000 <= 10^8`) still holds, and the audited verifier's
check `C0*c_B >= 1000` is the correct form of the condition. **Repair: replace
`(40000/21)B^4` by `(40/21)B^4`.** The packet's shorthand
`floor((nL/(1000u))^{1/4}) >= B` is the same statement for integer `B`; the
note's integer definition of `Bcap` avoids real fourth roots entirely, which
is the right implementation form.

Note the cap is at `Bcap`, not at `B`: `B < |g| <= Bcap` is not excluded by
length information (and cannot be, by the audited length-only-cap refutation,
composite-check Lemma 3.2, PASS in its audit). The audited note says exactly
this and closes the case with the purity test. **PASS.**

### 1.2 `K <= Kguard`

`sqrt(V) <= 1027/1000` since `(1027/1000)^2 = 1054729/10^6 >= 3307/3136`,
and `(1027/1000)^25 <= 2` (exact integer inequality). Hence
`sqrt(V)^L <= 2^{L/25} <= 2^{ceil(L/25)}` and
`K = ceil(L sqrt(V^L)) <= L 2^{ceil(L/25)} + 1 <= Kguard` for `L>=1`.
**PASS.** The consequence `J <= Kguard => J <= 4L 2^{L/25+1}` used later is
loose but valid (`2^{ceil(L/25)} <= 2^{L/25+1}` and `L <= L 2^{ceil(L/25)}`).

### 1.3 (LEN) for the original decoder `E`

(LEN) is the statement that the audited `W_band` decoder `E`, after checks
(V1)-(V3), returns `|g|<=B` with probability `>=1-2^-u` at `n>=C0 N*` for
*every* truth `|S|<=B`. The audited note's verdict table lists it as OPEN,
Sec. 4 closes with "(LEN) remains open; no counterexample for
decoder-produced simple candidates is exhibited here or in the audited
notes", and Sec. 8 repeats that the original (COMP) is not proved. I found no
passage that proves (LEN) for `E` by seed counting or otherwise. **The honest
OPEN status is PASS.** What is proved is the replacement (LEN*) for the new
branch `B*`, whose guards make the length event impossible rather than
unlikely.

## 2. The gap lemma (packet item 2)

Fix a candidate `g` with `WinSep(2/5-1/L)` (pairwise window distance
`>= 2L/5-1`), simple spectrum, `J=|g|<=Kguard`, `L>=400` (the branch enforces
`J>=6L/5` as well). For a read `y`, `d_g(y)=min_x Hamming(y,W_x^g)`. For a
clean window `w`, `e(w)=E[d_g(Y)]`, `Y` a noisy read of `w`. Let `S` be any
truth in `C_506` not a rotation of `g`, `h=|S|`, windows `w_z`, `z in Z_h`,
`delta_z = dist(w_z,{W_x^g})`, `x(z)` a nearest window, `delta-bar` the average
of the `delta_z`. The claim is
`E_S[d_g] - E_g[d_g] >= delta-bar/4 >= L/(4h)`.

### 2.1 Lemma 5.1 (delta-sequence): PASS

(i) `|delta_{z+1}-delta_z| <= 1`. With `x=x(z)`, comparing `w_{z+1}` to
`W_{x+1}^g`: the first `L-1` coordinates are charged to the last `L-1`
contributions of `delta_z`, the last coordinate adds at most `1`. Symmetrically
in the other direction. Valid for all `h,J` (indices mod `h`, resp. mod `J`).

(ii) If `delta_z,delta_{z+1} < 7L/50` then `x(z+1)=x(z)+1`. Uniqueness: any
other window is at distance `>= (2L/5-1)-delta_z > (13/50)L-1 > 7L/50 >
delta_z` from `w_z` once `L>25/3`, so the nearest window is unique. Increment:
otherwise `dist(W_{x(z)+1}^g, W_{x(z+1)}^g) <= (delta_z+1)+delta_{z+1}
< (7/25)L+1 < 2L/5-1` for `L>50/3`, contradicting `WinSep` (distinct indices
give distinct windows). **PASS.**

(iii) `delta-bar >= L/h`, i.e. `sum_z delta_z >= L`, by cases:

* *Some `delta_{z0} >= 7L/50`.* With `P=max delta_z`, Lipschitz (i) along the
  forward path gives `delta_{z0+i} >= P-i` for `0<=i<P`; the indices are
  distinct mod `h` because `P<=L<=h` (using `h>=L`, true for every class truth,
  whatever its length relative to `J`). So
  `sum delta_z >= P(P+1)/2 >= L` for `L>=4650/49`, in particular `L>=400`
  (verifier). This case covers rival truths *shorter* than `g` (`h<J`):
  an all-good configuration would force `J|h`, hence `h>=J`, so shorter rivals
  always land here.
* *All `delta_z < 7L/50`.* By (ii), `x(z)=x0+z` in `Z_J` for all `z`; wrapping
  around `Z_h` forces `J|h`. Summing the Hamming distances coordinatewise,
  `sum_z delta_z = L * #{j in Z_h : S_j != g_{x0+j}}` (each position lies in
  exactly `L` windows). The count is `>=1`: `0` would make `S` a repetition of
  `g` — imprimitive if `h>J` (excluded from `C_506`), a rotation of `g` if
  `h=J` (excluded by hypothesis). This covers same-length rivals (`J|h`
  trivially) and longer rivals (`h>J`), including *near-periodic* ones: a
  one-letter defect in a repetition of `g` is primitive with count exactly
  `1`, giving `delta-bar = L/h`, so the bound is tight in that case and no
  stronger uniform bound exists. **PASS**, with the scope remark that the
  branch application has `J>=6L/5` (the lemma's proof needs only `J>=1` and
  distinct windows, which `WinSep` at `L>=400` supplies).

### 2.2 Lemma 5.2 (per-window means)

(a) `e(v_x) <= L/20` is immediate from `d_g(Y) <= dist(Y,v_x)`. The lower
bound `e(v_x) >= L/20 - JL2^{-L/3}` uses
`d_g(Y) >= dist(Y,v_x) - sum_{x'!=x} (dist(Y,v_x)-dist(Y,v_{x'}))_+`
(valid: bound the minimizing window's term by the sum), each summand
`<= L * P(dist(Y,v_{x'}) <= dist(Y,v_x))`.

**The Hoeffding step as written is wrong.** The audited proof bounds the
probability by `exp(-2L(9/25)^2) = exp(-(162/625)L)`. For a sum of `L`
independent variables in `[-1,1]` (range length `2`) with mean `mu>=(9/25)L`,
Hoeffding gives `exp(-2mu^2/(L*2^2)) = exp(-mu^2/(2L))`, i.e. exponent
`(81/1250)L = 0.0648L`, not `(162/625)L = 0.2592L`. Since
`0.0648 < (ln2)/3 = 0.231`, plain Hoeffding does **not** yield `2^{-L/3}`.
(My verifier checks `81/1250 < 693/3000`.)

**Repair (inside the note's own machinery):** the same Markov-mgf estimate
proved in (b) at `delta=0` gives, for clean window `v` and rival window
`v'` at distance `D'>=2L/5-1`, with type-11 factor `<=2^{-6/5}`,
`P(dist(Y,v')<=dist(Y,v)) <= (2^{-6/5})^{D'} <= 2^{-(6/5)(2L/5-1)} <= 2^{-L/3}`
for `L>=90/11` (exponent `(6/5)(2L/5-1) >= L/3` iff `(11/75)L>=6/5`).
So the statement of (a) is correct; only its proof must be replaced.
Verdict: **statement PASS with the stated repair; proof as written FAIL.**

(b) `delta<7L/50`, nearest window `v`:
`E[dist(Y,v)] = L/20 + (14/15)delta` (per position: `1/20` on agreements,
`59/60` on disagreements; difference `56/60`). The mgf factors at `s=1`,
recomputed exactly (`e in [27/10,28/10]` bracketed by series): type-11
`(19/20)e^{-1}+e/60+1/30 <= 2^{-6/5}` (`0.4282 <= 0.4353`, tight);
type-10 `(19/20)e+e^{-1}/60+1/30 <= 27/10 <= 2^{29/20}`; type-01
`19/20+(e+e^{-1})/60+1/60 <= 51/50 <= 2^{1/25}`. With
`n_{11}+n_{10}+n_{01}=dist(v,v')>=2L/5-1` and `n_{10}+n_{01}<=delta`, the
worst case is `n_{10}=delta` (replacement coefficients `53/20 > 31/25`),
giving exponent `[-(12/25)L+6/5+(53/20)delta] <= [-(109/1000)L+6/5]` in
`ln2` units. Summing over `J<=4L2^{L/25+1}` windows,
`eps_L <= 4L^2 2^{-(69/1000)L+11/5} <= 1/50` for `L>=400` (endpoint
`L=400` exact integer check `(4*400^2*50)^5 <= 2^{127}`, plus the monotone
ratio `((L+1)/L)^2 2^{-31/500}<=1`). **PASS.**

(c) `delta>=7L/50`: `d_g(Y) >= delta - dist(Y,w)` pointwise by the triangle
inequality against every window; expectation `delta - L/20`. **PASS.**

### 2.3 Lemma 5.3 and Theorem 5.4: PASS

Lemma 5.3: good indices form cyclic runs; within a run `x(z)` increments by
`1`, each run contributes at most `J` to `sum_x |visits_x - ell/J|` (in fact
at most `J/2`); the number of runs `R` is at most the number of bad indices;
the bad part contributes at most `2 beta h`. Hence
`TV(freq,uniform) <= beta(J/2+1)`. The parenthetical citation for the
`beta=0` uniform case should be Lemma 5.1(ii), not (iii); immaterial. **PASS.**

Theorem 5.4 decomposition
`avg_z[e(w_z)-e(v_{x(z)})] + (avg_z e(v_{x(z)}) - avg_x e(v_x))` is exact.
Second term: `>= -TV*(max-min) >= -TV*JL2^{-L/3}` by 5.2(a) (repaired);
for `beta>0`, `beta <= delta-bar/(7L/50)` and `J>=2` gives magnitude
`<= (50/7) delta-bar J^2 2^{-L/3} <= delta-bar/1000` (endpoint + monotonicity;
verifier). First term: good `z` with `w_z=v_{x(z)}` contribute `0`; the others
contribute `>= (14/15)delta_z - eps_L`, and their count is at most
`sum_good delta_z`, so the averaged penalty is at most `eps_L * delta-bar_good
<= delta-bar_good/50` — the factorisation is correct because `count/h <=
delta-bar_good`. Bad `z` contribute `>= delta_z - L/10 >= (2/7)delta_z`.
Total `>= (2/7 - 1/50 - 1/1000) delta-bar = (1853/7000) delta-bar >=
delta-bar/4`. With Lemma 5.1(iii), `>= L/(4h)`. **PASS**, for every rival
`S` (shorter, same length, longer, near-periodic — Sec. 2.1), conditional on
the 5.2(a) repair. The scope is exactly: candidate `g` `WinSep` with
`J<=Kguard` (so the `eps_L` and TV bounds close), rival `S` any `C_506`
truth not a rotation of `g`. No `WinSep` assumption on `S` is used or needed.

## 3. The branch-coupled composite test (packet item 3)

### 3.1 Work caps: PASS with stated repairs

Per block, with `U` the `Clust` seed cap for `N_A` A-reads
(`U=floor((N_A L/192)^{1/4})`), `m'=min(floor(n_b/U), n_b-N_A)` B-reads,
`J<=min(U,m_A)` survivor majorities:

* Brute-force nearest-majority distances cost `m'JL` per read set, and
  `m'<=n_b/U`, `J<=U` give `m'JL <= n_b L`. This is the worst-case cap that
  makes the test `O(nL)`; it is correctly stated. (`U=0` is excluded before
  distances are computed: the block fails at step 1.)
* `Clust` costs `O(N_A L)` per block (audited Lemma 3.2). Simulation
  generation is `O(m'L)` in coin operations (see the repair below).
  Sum over `nb` blocks: `O(nb*n_b*L)=O(nL)`.
* Repairs needed for a literal worst-case reading:
  1. *Compute all block parameters once* (`n_b,N_A,U,m_A,m',Bcap,Kguard`,
     the purity threshold constants) before the block loop. Recomputing
     `U` by binary search in every block would cost `O(nb log n)`, not
     `O(nL)` uniformly in `n` at fixed `L=400`. Computed once, each is
     `O(log n)` or `O(L)` word operations, hence `O(nL)` under the top guard
     `n>=L>=400`.
  2. *Count the per-block (V1)-(V3) cycle checks and the one-time `K`
     evaluation.* The cycle check is `O(JL)` per block; summing,
     `O(nb*J*L) <= O(sqrt(nb*n)*L) <= O(nL)` since `J<=sqrt(N_A)`. Computing
     `K=ceil(L sqrt(V^L))` once costs `O(L^2)<=O(nL)` under `n>=L`
     (composition3 Sec. 2.4), or use `Khat=L2^{L/25}+1>=K` in `O(L)` bits
     (middle-band3 audit A.2.8). Canonicalisation + Boyer-Moore majority is
     `O(nb*J)` letter comparisons `<= O(sqrt(nb*n)) <= O(n)`, as stated.
  3. *Bounded-time simulation coins.* Generating exact Bernoulli(`1/20`)
     substitutions and uniform starts by rejection sampling has no finite
     worst-case bound, so "`O(m'L)` coin operations" does not by itself
     prove worst-case `O(nL)`. Repair (constants unchanged): generate each
     simulated read from a fixed number of random words — `b` bits per
     coordinate and `r` bits for the start, chosen so the total per-read TV
     from `q_g` is `<=tau/(100L)` (per-coordinate TV `<=4*2^{-b}` from
     partitioning `[0,2^b)` into keep/each-substitute intervals, start TV
     `<=J/2^r` from a random word mod `J`; since `tau>=sqrt(25L/n)`,
     `b,r=O(log(nL))`, `O(1)` words per coordinate in the word-RAM model).
     The simulated law is then within TV `tau/(100L)` per read of `q_g`, so
     its `d_g`-mean `mu'` satisfies `|mu'-E_g|<=tau/100`, and the Bernstein
     deviations below are taken at `0.99*tau` (exponent
     `(0.99)^2*25/3>=8`, still `<=exp(-8)`), closing both Lemma 6.1 and 6.2
     with the same budgets. Alternatively the model may take exact uniform
     word generation as a primitive; one of the two must be stated.

### 3.2 Exact integer precision: PASS

The test `Dbar <= Ehat + 2tau`, `tau=sqrt(25L/m')`, `m''=m'`, is
`S_B - S_sim <= 0` or `(S_B-S_sim)^2 <= 100Lm'` in integers; the square is
`O(1)` words (values `<=nL`, squares `<=2` words up to constants).
`Bcap` by binary search and the guard `m'L>=100*Bcap^3` are saturated exact
comparisons. The only place a rational threshold appears is `WinSep`:
`dist >= 2L/5-1` must be implemented as the integer test `5*dist >= 2L-5`
(my verifier checks the equivalence). With that spelling, **no floating
point occurs anywhere in the branch or in `VERIFY_u`**.

### 3.3 Concentration and error budget: PASS

Variance fact: conditional on a start, `d_g` changes by at most `1` per noise
coordinate, so Efron-Stein gives `Var<=L` (the sharp constant is `L/4`; `L`
is safe). Unconditionally `Var<=L+Var_x(e(v_x))<=L+1`, since the range of
`e(v_x)` is `<=JL2^{-L/3}<=1/100` by repaired 5.2(a)
(`4L^2 2^{-(22/75)L+1}<=1/100` at `L=400` plus monotonicity). This applies to
B-reads under the truth only when the candidate windows are the truth's
windows (completeness, candidate a rotation of `S`) and to simulated reads
under the candidate (soundness, candidate `WinSep` with `J<=Kguard` from the
guards). Both uses are correctly scoped in Lemmas 6.1/6.2.

Bernstein: the applications are one-sided, so
`P(avg-mu>=tau) <= exp(-m'tau^2/(2Var+(2/3)Ltau))` with no factor `2` is the
right form; the preamble's two-sided display omits the factor `2`, but even
with it, `2exp(-25/3)<=1/256` (verifier: `e^8>=512`). Denominator
`2(L+1)+(2/3)L/40<=3L` for `L>=400`, exponent `>=25/3>=8`. **PASS.**

Completeness (Lemma 6.1): per block, `Clust` failure `<=1/48` (imported,
Sec. 4.1) plus three one-sided Bernstein events (the third,
`Ehat>L/20+tau`, is unnecessary for the implication but harmless in a union
bound) `<=3/256`; total `<=1/24`. The floor chain
`n_b>=4*(192B^4/L)`, `N_A>=192B^4/L` follows from `n>=1536*nb*B^4/L` since
`X=192B^4/L>=192L^3>=1` (my verifier checks the endpoint form
`4X-3/2>=X`; the full floor argument is in Sec. 4.1). The `m'` guard at this
scale, `m'>=100*Bcap^3/L`, is proved in Sec. 4.1 below. Majority:
`P(Bin(nb,1/24)>=nb/2)<=exp(-nb D(1/2||1/24))`, `D=(1/2)ln(144/23)>=ln2`,
failure `<=2^{-(u+1)}<=2^-u`. **PASS.**

Soundness (Lemma 6.2): conditioned on the A-reads, if guards pass and `g_b`
is `WinSep` not a rotation of `S`, then `|S|<=B<=Bcap` (promise, Sec. 1.1),
`m'>=100|S|^3/L`, `tau<=1/40`, `3tau<=delta-bar/8` (needs `|S|>=144`, true
since `|S|>=L>=400`), so a purity pass needs
`Dbar <= E_S[d_{g_b}] - delta-bar/8`. Hoeffding on `[0,L]` gives
`exp(-m'delta-bar^2/(32L^2)) <= exp(-25/8) <= 1/22`
(`e^{25/8}>=22` via `e^3*(9/8)`; `m'/|S|^2>=100|S|/L>=100`). Plus the
simulation-side Bernstein `1/256`: total `1/22+1/256 = 139/2816 <= 1/20`.
The margin is thin (139/2816 vs 1/20) but exact. Majority:
`D(1/2||1/20)=(1/2)ln(100/19)>=ln2`, failure `<=2^-u`. **PASS.**

### 3.4 `VERIFY_u`: PASS with stated repairs

`VERIFY_u` (interface exponent `u`, internal `nb=u+1`) recomputes the winning
block: header guards with saturated arithmetic first, then plurality of each
`M_j` in its assigned A-reads, simple-cycle spelling, `WinSep(g)`, B- and
simulated-read distances, and the integer purity test. Work on
branch-produced certificates is `O(nL)`: plurality `O(m_A L)`, cycle
`O(JL)`, distances `O(m'JL)<=O(n_b L)` by the checked `m'J<=n_b`, and
`WinSep` `O(J^2L)<=O(nL)` by Sec. 7.3 as repaired in Sec. 3.1/4.1
(`Bcap^2<=n` from `Bcap^4<=nL/(1000u)<=n^2`, using `L<=1000un`, which follows
from the header checks `n>=L`, `u>=3`; the audited Sec. 7.3 displays `n^4`/`n^3`
in place of `n^2`/`n` — an exponent typo, conclusion correct, and the audited
verifier checks only the weaker incorrect chain).

Repairs to the specification as written:

1. *Exact field lengths first.* The certificate must be rejected unless it
   contains exactly `J` majorities of length `L`, exactly `m_A` assignments
   in `[1,J]`, and exactly `m'` simulated reads of length `L`, all checked
   from the header before any entry loop, with header integers compared
   under saturation (bit-length cap) so a malformed certificate cannot force
   super-`O(nL)` parsing. The audited text says envelope checks precede
   entry reads; the field-length checks should be named explicitly.
2. *Plurality = max-count.* Seeds are not in the certificate, so the
   tie-keep-seed rule of `Clust` cannot be recomputed; `VERIFY_u` must check
   that each letter of `M_j` attains the maximum count in its assigned reads
   (which branch-produced certificates satisfy, tie rule included).
3. *`WinSep` reachability.* The `O(J^2L)` bound is invoked only after the
   header has established `J in [ceil(6L/5), Bcap]` and `n>=L`, `u>=3`;
   then `Bcap>L` is the maximiser term, `1000*Bcap^4*u<=nL`, and
   `J^2L<=Bcap^2 L<=nL` by the corrected chain above. Stated in that order
   the bound is **PASS**.

With these, (P-complete)'s "verified" half is genuine: on the majority-success
event the first majority block's certificate passes every recomputation
(majorities are the true windows, the cycle spells a rotation of the
canonical `g`, the purity test is the block's own passed test).

## 4. The branch `B*` under Definition P (packet item 4)

### 4.1 (P-complete) on `W_band`: PASS with stated repairs

`N_q(B,L,u)=ceil(1536 B^4(u+1)/L)`, `c_q=4096/c_B=215040000`.
`N_q <= 2*1536B^4(u+1)/L` (ceil absorbed since the argument is `>=1`) and
`3072(u+1)<=4096u` for `u>=3` (equality at `u=3`), so
`N_q <= (4096/c_B) N*(B,L,2^-u)` by `X5(2)` — applicable since on `W_band`,
`B>=h>=6L/5>L`. Per block at `n>=N_q`: with `X=192B^4/L>=192L^3>=1`,
`n_b=floor(n/nb)>=8X-1` and `N_A=floor(n_b/2)>=4X-3/2>=X`, the audited ceiling
gives `U>=B`, and `Clust` at `t0=3` recovers the exact windows with failure
`<=1/48`. This imports middle-band3 Theorem 3.7 only at its audited scope:
base confidence `t0=3` (range `3<=0.02L/ln2` holds for `L>=400`), `G=64`,
and the audit's repaired tails; the aggregation is the branch's own
`nb=u+1` strict majority with a Chernoff bound, **not** the original
Lemma 3.8 with `g=ceil(t/3)`, which the middle-band3 audit found FAIL and
the audited note correctly disavows. Deterministic guards pass on the exact
event: `J=h in [6L/5,K)`, `h<=B<=Bcap` (`1536>=1000`, Sec. 1.1),
`h<K<=Kguard`.

The `m'`-guard chain in Lemma 6.1 needs two clarifications, both closable:

* `m'=floor(n_b/U)`: the `min` with `n_b-N_A=ceil(n_b/2)` is resolved because
  `U>=B>=2`, so `floor(n_b/U)<=n_b/2<=ceil(n_b/2)`.
* `Bcap^3/L<=X'/20`: from `1000*Bcap^4*u<=nL` and `n<=12uN_A` (so
  `Bcap^4<=3N_AL/250`; the audited text drops the factor `L` in the middle
  expression `nL<=12uN_A` — with it restored the stated bound is correct;
  `n<nb(n_b+1)`, `n_b<=2N_A+1`, `nb=u+1<=4u/3` give `n<=12uN_A` for `u>=3`,
  `N_A>=1`). If `Bcap=L` via the `max` rather than the maximiser term, the
  inequality `1000L^4u<=nL` still holds at the completeness scale because
  `nL>=1536(u+1)B^4>=1000uL^4` (`B>=L`). Then
  `Bcap^3/L <= (3/250)^{3/4}X' <= X'/20`, while
  `m'>=n_b/U-1>=7X'-1>=5X'>=100Bcap^3/L`, using
  `n_b/U>=2*192^{1/4}N_A^{3/4}L^{-1/4}`, `192^{1/4}>=37/10`, `X'>=1`
  (`X'^4=N_A^3/L`, `N_A>=192L^3`). All constants rechecked in my verifier.

With Sec. 3.4, the returned certificate verifies. **PASS with the stated
repairs.**

### 4.2 (P-sound): PASS in the Definition P scope, for every truth length in it

Definition P requires: for every `L>=2`, `B>=L`, `S in C_506` with
`|S|<=B`, `u>=3`, `n>=C0 N*(B,L,2^-u)`,
`Pr[verified wrong return] <= 2^-u`. The audited proof covers exactly this,
including truths outside `W_band` (non-separated, any regime length
`L<=|S|<=B`) and truths whose length is "longer than `Bcap`" in the only
sense the promise allows: under `n>=C0N*(B)`, Sec. 1.1 gives
`B<=Bcap`, hence `|S|<=Bcap` automatically — there is no in-scope truth
longer than `Bcap`. For such `S` and any `WinSep` candidate `g_b` with
`J<=min(Bcap,Kguard)` (guards), Theorem 5.4 gives the gap
`>=L/(4|S|)`, the `m'` guard converts it to the sample exponent
`m'/|S|^2>=100|S|/L>=100`, and Lemma 6.2 + Chernoff bound every wrong
majority return by `2^-u`. The `B=L` sub-case is included (`Bcap>=L` by the
`max`; `m'>=100L^2`; `|S|=L>=400`). **PASS for the claimed quantifiers.**

Equally important is what is *not* claimed: soundness for a truth with
`|S|>B` (equivalently, without the promise `n>=C0N*(|S|)`) is false in
general by the audited all-input obstruction (Theorem 3.3' of
composition3/middle-band-certified: any branch complete on a simple `g`
mis-decodes some `S_k` with `|S_k|->infty`), and for `|S|>Bcap` the gap
`L/(4|S|)` and the `m'` guard (calibrated to `Bcap`, not `|S|`) no longer
close. The audited note never asserts this stronger statement; Sec. 6
Lemma 6.2 assumes `|S|<=B` throughout. Any reading of the note as
all-length soundness would be **FAIL**, but that reading is the note's
explicit non-claim. Also note (P-sound) needs no guard-inactivity lemma:
if `u>n` or `n<L` the branch abstains (soundness trivial), and at the
promise scale both guards are inactive anyway.

### 4.3 Exponent `u+1`, `VERIFY_u`, factor 5, `L<400`

* `L<400` abstains at guard 1 and `VERIFY_u` rejects at its header; since
  `H_q=W_band` already requires `L>=400`, (P-complete) is unaffected and
  (P-sound) is trivial below 400. **PASS** (this is repair (iii) of the
  composite-check audit, correctly applied).
* Reconciliation: the branch is run at interface exponent `u` with
  `nb=u+1` internal blocks and absolute per-block bounds (`1/24`, `1/20`);
  majority failure is `<=2^{-(u+1)}<=2^-u` in probability only. `VERIFY_u`
  is the fixed predicate of Definition V at interface `u` and recomputes the
  internal purity test on the winning block's certificate reads; no
  monotonicity of tests in the exponent is used or needed. This is exactly
  repair (ii) of the composite-check audit. **PASS.**
* Factor 5: Sec. 7.1's paragraph must be corrected. As written it says the
  interface constant is `C0=5*C0^{int}` and that this is "absorbed by taking
  `C0=10^8`". Read literally as a quoting of internal lemmas at exponent
  `u+1`, that is false arithmetic: Lemma 4.1 at internal exponent would need
  `C0^{int}>=1000/c_B=52500000`, so `5*C0^{int}>=262500000>10^8`. The reason
  `C0=10^8` nevertheless works is that **no such quoting occurs**: `Bcap` is
  defined at interface `u`, Lemma 4.1 uses `X5(2)` at `t=u` directly
  (`C0*c_B/1000=40/21>=1`), Lemma 6.2's hypothesis is the interface promise
  `n>=C0N*(B,L,2^-u)`, and the `u->u+1` shift is paid only in probability
  (`nb=u+1` blocks), never in a sample threshold at `2^{-(u+1)}`. Corrected
  statement: *the factor 5 of `X2'(c)` is not used in Theorem 7.1; `C0=10^8`
  is justified directly at interface `u`.* With that replacement,
  **the `C0=10^8` claim is PASS**. (Had `Bcap` been defined at `u+1`, the
  same `C0` would still suffice: `u/(u+1)>=3/4` gives
  `nL/(1000(u+1))>=(40/21)(3/4)B^4>=B^4`.)

## 5. What is discharged of `X8'`, and what remains (packet item 5)

`X8'` (composition3 Sec. 4) asks for a promise-certified branch with home
class `H_8={S in C_506 : 6L/5<=|S|<K}` (all `L>=2`, separated or not),
`N_8<=c_8N*`, (P-complete) on all of `H_8`, (P-sound) for all `|S|<=B`,
`O(nL)` work.

Discharged by Theorem 7.1 (as repaired above): a promise-certified branch
with the strictly smaller home class
`W_band={L>=400, 6L/5<=h<K, WinSep(2/5-1/L)}`, `C0=10^8`,
`c_q=215040000`, `N_q=ceil(1536B^4(u+1)/L)`. In composition3's status table
this closes the "`X8'`: `h`-correct on `W_band`; verified form OPEN" row:
the verified form on `W_band` is now proved, including a (P-sound) clause
for this branch. As one member of the selector family with `H_q=W_band` it
is complete and sound wherever it is the designated branch.

Not discharged:

1. (P-complete) on the residual `R2 \ W_band` (truths in the band that are
   not `WinSep`, and all band truths with `L<400`). `B*` cannot be complete
   there by construction: its final check rejects every non-`WinSep` word,
   including a correctly decoded residual truth. A residual branch (or a
   different decoder + certificate) is still required for `X8'`.
2. A generic `(P-sound)` self-check usable by the other branches
   (`X6'`, `X7'`, `X9'`, `X10'`). The Sec. 6 test is coupled to `B*`'s own
   block certificates, `WinSep` candidates, and caps; it is not a
   `Psi(Y,g,u)` for arbitrary presented `g`. The original uncoupled (COMP)
   remains open (audited Sec. 8 is honest about this), exact `(O3)` remains
   open and bypassed, and no lower bound on composite testing is proved or
   claimed — correctly, since Sec. 6 is a positive `O(nL)` result in its
   scope.

So Theorem 3.1'' of composition3 remains conditional on the remaining
branches; milestone 2 remains open. The audited note states both points
correctly. **Verdict on the note's `X8'` claim: PASS.**

## 6. Corrected statements (summary)

1. **Lemma 4.1 factor.** `nL/(1000u) >= (C0 c_B/1000)B^4 = (40/21)B^4 >= B^4`
   (not `(40000/21)B^4`). Condition: `C0>=1000/c_B=52500000`.
2. **Lemma 5.2(a) proof.** Replace the Hoeffding step by the Markov-mgf bound
   `P(dist(Y,v')<=dist(Y,v)) <= 2^{-(6/5)(2L/5-1)} <= 2^{-L/3}` (type-11
   factor `<=2^{-6/5}`), as in 5.2(b) at `delta=0`. Statement unchanged.
3. **Work accounting.** Block parameters (`U,m',Bcap,Kguard`) computed once;
   per-block (V1)-(V3) and the one-time `K`/`Khat` charged `O(nL)` as in
   Sec. 3.1; simulated reads generated with bounded-time coins and bias
   `<=tau/100` (or an exact-uniform-word primitive stated), Bernstein
   deviations at `0.99tau`.
4. **Integer forms.** `WinSep` test as `5*dist>=2L-5`; certificate field
   lengths (`J` majorities, `m_A` assignments in `[1,J]`, `m'` reads) checked
   from the header; plurality in `VERIFY_u` = max-count predicate.
5. **Sec. 7.3 exponent.** `Bcap^4<=nL/(1000u)<=n^2` iff `L<=1000un` (true by
   header checks), hence `Bcap^2<=n` and `J^2L<=nL`.
6. **Lemma 6.1 floors/`m'` guard.** `m'=floor(n_b/U)` since `U>=2`;
   `nL<=12uN_AL` (factor `L` restored); `Bcap=L` case of
   `1000*Bcap^4*u<=nL` at the completeness scale by `B>=L`.
7. **Sec. 7.1 factor 5.** Delete the `C0=5*C0^{int}` absorption sentence;
   Theorem 7.1 is proved directly at interface `u` (`X2'(c)` unused),
   with `C0=10^8` from `C0*c_B/1000=40/21>=1`.
8. **Bernstein display.** One-sided form as applied; the two-sided form
   carries a factor `2`, also within the `1/256` allowance. The third
   completeness event `Ehat>L/20+tau` may be dropped.

None of these repairs changes `C0=10^8`, `c_q=215040000`,
`N_q=ceil(1536B^4(u+1)/L)`, the gap constant `1/4`, or any verdict in the
audited note's table except that Lemma 5.2(a)'s *proof* (not statement) is
recorded as FAIL as written.

## 7. Finite verifier

`python3 docs/research/verify_506_r2_length_composite_audit.py` (336 checks,
ends `r2-length-composite-audit checks passed`) checks independently, with
exact `Fraction`/integer arithmetic and series brackets for `ln2` and `e`:

* `e in [27/10,28/10]`, `e^(1/8)>=9/8`, `e^(25/8)>=22`, `e^8>=512`;
  `ln2 in [0.693,0.7]` and the `c_B` numerator `45472/65625`;
* `C0*c_B/1000 = 40/21 >= 1`, `1536(u+1)>=1000u` at `u=3`,
  `2*1536(u+1)=4096u` at `u=3`, `c_q=215040000`, ceil absorber `>=1`;
* `sqrt(V)<=1027/1000`, `(1027/1000)^25<=2`;
* mgf bounds (type-11/10/01) and the replacement worst case; rate `-109/1000`;
  the Hoeffding-insufficiency check `81/1250 < 693/3000` and the mgf-repair
  exponent `(11/75)*400 >= 6/5`;
* decay endpoints (`eps_L(400)<=1/50`, range `<=1/100`, TV coefficient
  `<=1/1000`) with the common monotone ratio `((L+1)/L)^2 2^{-31/500}<=1`;
  mean gap `>=9/25` at `L=400`;
* delta thresholds, `gamma=1853/7000>=1/4`, `144<=400`, Bernstein denominator
  `<=3L` at `L=400`;
* budgets `1/22+1/256<=1/20`, `1/48+3/256<=1/24`, `25/3>=8`, Chernoff
  conditions `100>=76`, `144>=92`;
* floors: `192^{1/4}>=37/10`, `(3/250)^{3/4}<=1/20`, `X'>=1` endpoint,
  completeness floor endpoint, `n<=12uN_A` coefficient grid;
* corrected work bound `400<=1000*3*400` and the `WinSep` integer-form
  equivalence on a grid.

The audited verifier `verify_506_r2_length_composite.py` at `932b3f8` was
re-run unchanged: `r2-length-composite checks passed (51 checks)`. Its blocks
check the same constant arithmetic at the audited (pre-repair) statements;
it does not check the Hoeffding factor, the Sec. 7.3 exponent chain, or any
universal proof step, and its Sec. 9 list is accurate about that scope
except that the work-bound block verifies the incorrect intermediate chain
noted in Sec. 3.4 above. Finite checks are evidence for the finite instances
and endpoint inequalities only; the universal statements are the arguments
in Secs. 1-5.

## Ledger

* **Question.** Independent audit of the R2 length-and-composite note at
  `932b3f8`: (1) length guards `|g|<=Bcap`, `|g|<=Kguard`, `B<=Bcap` under
  `n>=C0N*`, and the status of (LEN) for the original decoder; (2) the gap
  lemma `E_S[d_g]-E_g[d_g]>=delta-bar/4>=L/(4|S|)` for every rival length;
  (3) the branch-coupled `O(nL)` composite test (caps, exact integer
  precision, concentration, error budget); (4) branch `B*` under Definition
  P at `N_q=ceil(1536B^4(u+1)/L)`, `c_q=215040000`, including truths outside
  `W_band`/longer than `Bcap`, internal `u+1`, `VERIFY_u`, factor 5,
  `L<400`; (5) what is discharged of `X8'`.
* **Result.** `B*` is promise-certified on `W_band` after repairs: caps and
  `B<=Bcap` PASS (factor corrected to `40/21`); (LEN) for `E` honestly OPEN;
  gap lemma PASS for all rival lengths conditional on replacing the
  Lemma 5.2(a) Hoeffding step (factor-4 error) by the mgf bound;
  test/work/concentration PASS with bounded-coin, precomputation, and
  `VERIFY_u` specification repairs; (P-complete) PASS; (P-sound) PASS for
  every `S` with `|S|<=B` at `n>=C0N*` (hence `|S|<=Bcap` under the promise)
  and FAIL/not claimed outside that scope; factor-5 paragraph corrected
  (direct interface proof, `X2'(c)` unused); `X8'` discharged only on
  `W_band`, residual open.
* **Epistemic class.** Independent audit: re-derived proofs, exact finite
  constant checks, and source-scope reconciliation. Imported audited facts
  (`Clust` at repaired scope, `X5(2)`, `X2'(c)` as context) used at their
  audited scopes. No new estimator theorem beyond the audited note's, no
  Lean, no general lower bound, no milestone completion.
* **Assumptions.** `#506` scope lock; `eps=1/20`; Definition P/V of
  composition3 (audited); middle-band3 `Clust` Theorem 3.7 with audit
  repairs at `t0=3`; `X5(2)` with `c_B=1/52500`; standard Hoeffding/Bernstein/
  Efron-Stein/Chernoff forms as stated.
* **Evidence.** Audited note and verifier at `932b3f8` (verifier re-run:
  51 checks pass); context notes/audits at `66928c1` listed in the header;
  `verify_506_r2_length_composite_audit.py` (336 exact checks); derivations
  in Secs. 1-5.
* **Failed approaches.** Plain Hoeffding for Lemma 5.2(a) (exponent short by
  factor 4; repaired by mgf). Reading Sec. 7.1 as an internal-exponent
  quoting with factor 5 absorbed by `10^8` (arithmetic fails; direct
  interface proof used instead). Per-block recomputation of `U`/`Bcap`
  (breaks literal worst-case `O(nL)`; precompute once). Rejection-sampled
  simulation coins with unbounded worst case (bounded-bias generation
  repaired). All-length soundness beyond the promise (refuted by Theorem
  3.3'; not claimed by the audited note).
* **Recommended next packet.** (i) Apply the Sec. 6 repairs to the audited
  note (one-line fixes except Lemma 5.2(a) and the coin specification).
  (ii) Residual band: a (P-complete) branch on `R2\W_band` (and `L<400`
  truths) to discharge full `X8'`. (iii) Decide whether the purity
  certificate can be uncoupled from `B*` (test from `(Y,g,u)` alone), which
  would serve the other regimes' (P-sound) clauses.
* **Branch and commit.** `research/506-s49-r2laudit-20261211`; this note and
  `verify_506_r2_length_composite_audit.py` are committed on that branch
  (signed commits). The audited branch
  `research/506-s49-r2len-20261211` at `932b3f8` was not edited.
