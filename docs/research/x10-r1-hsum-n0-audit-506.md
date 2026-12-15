# Independent audit of `x10-r1-hsum-n0-506.md`: AGG-ID/AGG-INSUFF, SUB-EMP, SUB-POP, SIGN, REPLICATION, NO-LINAGG and the openness claim (#506 milestone 2, exactly `eps = 1/20`, `R1 (3C)` slice)

Status: **research audit note.** Packet `hsumn0audit` (issue #506,
milestone 2), branch `research/506-s50-hsumn0audit-20261215`, based on
`origin/research/506-s50-hsumn0-20261215` (`4bc789da`) with
`origin/optimal-noisy` (`e41c997d`) merged in (`ab3d4767`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) —
exactly `eps = 1/20` symmetric substitution, primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads
of common length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output. No other noise rate is considered; no general lower bound and
no milestone completion is claimed.

Audited note: [x10-r1-hsum-n0-506.md](x10-r1-hsum-n0-506.md) at
`4bc789da` (author's verifier
[verify_506_x10_r1_hsum_n0.py](verify_506_x10_r1_hsum_n0.py)).
**The auditor wrote none of the audited note.** Independent checker:
[verify_506_x10_r1_hsum_n0_audit.py](verify_506_x10_r1_hsum_n0_audit.py)
(written from the definitions; shares no code with the author's
verifier; standard library only, exact integers and `Fraction`s, no
randomness, no floating point in any decision; **174,321 exact
checks**, all pass).

Conventions: **PASS** means the claim as stated is correct at the
stated scope; **PASS with repair** means it is correct after the
recorded wording repair (no mathematical conclusion is changed);
**FAIL** is not used in this audit. Claims are labelled *proved*
(re-derived here), *imported* (audited elsewhere or standard), *finite*
(checked on listed instances only), *open*.

## 0. Verdicts

| Item | Verdict | Summary |
|---|---|---|
| 1. AGG-ID and AGG-INSUFF, product-of-averages bias | **PASS** | Re-proved: `A = D + off` with `off` the full `m^2` cross-read tensor, and `m P_J - X_J = (1/(m|J|)) sum_{a in J} off(x+a)`. AGG-INSUFF re-proved exactly (`(0^L,1^L)` versus `(even,odd)`): identical `(U,V,A)`, `D` difference exactly `L` at odd lags and `0` at even lags, class gap `>= L/(2b) > 2 eta`, half-gap `> eta`. Both balanced placements checked. |
| 2. SUB-EMP | **PASS with repair (wording only)** | Re-proved from the two-valued family `T_h`. The imported finite-population local CLT is used exactly in the regime where it holds (`min(s,m-s) -> infinity`, `p -> 1/2`, variance `-> infinity`); the edge regimes are handled by an elementary coupling, not by the CLT. Exact failure probabilities quoted in the note recomputed. Repair: the "Equivalently" conversion is qualified as an eventually-in-`L` statement. |
| 3. SUB-POP | **PASS with repair** | `s_0 = ceil((1600080/9) b^2 L (u + ln L))` re-derived exactly with `Fraction`s (the constant, the `0.018 n0` bracket, the FFT threshold at 56 versus 57). The FFT clause is a **bounded-`L`** statement, not an asymptotic `O(n0 L)` result and not an amortisation across reads: per-read FFT is `Theta(L log L)`, so the total is `Theta(n0 L log L)`. Wording repaired in the note and the gap map. The `mu_J` bridge is analysed in §4.3. |
| 4. SIGN | **PASS** | Re-proved: unbiasedness `E[A~] = D`; on the all-ones tuple `X~_J = L Z/m`, `Var = L^2 (2-2/m)`; `mu_4 <= 124`, Paley–Zygmund gives failure `>= 1/544` for `K < 200 b^2 L^2/9`; exact failure frequencies `1/2, 1, 1` recomputed. |
| 5. REPLICATION | **PASS** | Re-proved: `k` copies give `X_J = (k/m)(S_J/|J|)`, rounding error `<= 3m/(20k)`, recovery iff `k > 3m/10`; the cost is `O(m Lambda)` per call regardless of `k`. Sharpness *of the pattern*, not a lower bound on `H_SUM^eta`. |
| 6. NO-LINAGG | **PASS** | Re-proved from AGG-INSUFF: the class gap `>= L/(2b)` exceeds the audited gate gap `(3/5)/b_max`, so no `(U,V)`-gate can be within `gap/2` of both tuples' class sums. The diagonal `D` does aggregate linearly; its per-read core is `BLOCK-SUM`. One scope remark in §7. |
| 7. `H_SUM^eta` in `O(n0 L)` stays open; no lower bound | **PASS with repair** | The verdict table, §6 and the gap-map O3 entry all keep `H_SUM^eta` **OPEN** and `O3` **OPEN** and claim no lower bound. The note's title said "does not buy linearity", which reads as a negative theorem; repaired to "buys no proved linearity". The gap-map FFT phrase is repaired as in item 3. |

Summary: all seven items are correct at their stated scope. Two wording
repairs (bounded-`L` FFT scope; title/quantifier) and the requested
import-status update were applied as signed commits (§9). No
mathematical claim was refuted, and nothing here closes the `O(nL)`
time bound or `H_SUM^eta`.

## 1. Imports and audit status

The audited note's `§1.3` cited EQUIV-BLOCK, Lemma QS and Lemma IM as
unaudited imports. On `origin/optimal-noisy` they are audited and
re-audited: [x10-r1-blocksum-audit-506.md](x10-r1-blocksum-audit-506.md)
(EQUIV-BLOCK forward/reverse PASS; QS randomized form repaired R-QS;
IM adaptive form repaired R-IM) and
[x10-r1-blocksum-reaudit-506.md](x10-r1-blocksum-reaudit-506.md)
(R-QS/R-IM PASS, EQUIV-BLOCK unchanged). The audited note's citations
are updated accordingly (repair commit `7362f4b5`); this does not
change any verdict below. My checker independently re-checks the
spaced encoding consumed through class sums ([J]: target class sum
equals `c_k`, all other lags of the class vanish, both balanced
placements) and the QS/IM counts ([J]), as well as the
AGG/SUB/SIGN/REPLICATION constants ([A]-[H]).

## 2. Item 1: AGG-ID and AGG-INSUFF (PASS)

### 2.1 AGG-ID, re-proved

With `U_t = sum_r u^(r)_t`, `V_t = sum_r v^(r)_t`,
`v^(r)_t = u^(r)_t u^(r)_{t+x}`, and `D(s) = sum_r R^(r)(s)`,
`A(s) = sum_t V_t U_{t+s}`:

```
A(s) = sum_t sum_{r,s'} v^(r)_t u^(s')_{t+s}
     = sum_{r,s'} (v^(r) * u^(s'))(s)          (full m x m tensor),
D(s) = sum_{r} (v^(r) * u^(r))(s)              (diagonal),
off(s) := A(s) - D(s) = sum_{r != s'} ...      (all cross-read terms).
```

Also `sum_r F_a(u^(r)) = sum_r R^(r)(x+a) = D(x+a)`, since
`F_a(u) = R(x+a)` by definition. Hence for `P_J = (1/(m^2|J|)) sum_{a in J} A(x+a)`
and `X_J = (1/(m|J|)) sum_{a in J} D(x+a)`,

```
m P_J - X_J = (1/(m|J|)) sum_{a in J} off(x+a),        (BIAS)
```

so scaling the aggregate estimate back up leaves the entire
off-diagonal tensor as bias. *Finite:* my checker re-verifies
`A = tensor`, `D = diagonal`, `A - D = off` and (BIAS) for all tuples
at `L in {3,4,5}`, `x in {1,2}`, `m in {1,2}` (2,800 tuples).

### 2.2 AGG-INSUFF, re-proved

Let `L >= 4` be even, `x in [1,B0]` even with `x < L`, and
`T^A = (0^L, 1^L)`, `T^B = (even, odd)` with `even_t = 1 - (t mod 2)`,
`odd_t = t mod 2`. Since `t+x` has the same parity as `t`,
`v_t = u_t u_{t+x} = u_t` for both alternating reads, so
`V = even + odd = 1^L`; `U = even + odd = 1^L` as well, and for `T^A`
`U = V = 1^L`. Hence `A(s) = sum_t 1 = L` for both tuples. The
diagonals are `D^A(s) = L` for all `s` and `D^B(s) = L` for even `s`,
`0` for odd `s` (each alternating read contributes `L/2` at even lags
and `0` at odd lags). Since `x` is even, `1 in A_x` and `x+1` is odd; for
the class `J` containing `1`, every term `(D^A - D^B)(x+a)` is `0` or
`L`, and the term at `a = 1` is `L`, so

```
|X^A_J - X^B_J| = (1/(2|J|)) sum_{a in J} (D^A-D^B)(x+a)
                 >= L/(2|J|) >= L/(2b) > 2 eta = 3/(10b)   (L >= 4).
```

Any estimator with the same output on both tuples (in particular any
function of `(U,V)`, since `A` is itself a function of `(U,V)`) errs by
at least half the gap, `>= L/(4b) > eta`, on one of them. *Finite:* my
checker verifies the family for `L in {4,6,8,10,12,16}`, `x in {2,4}`,
`b in {1,2,3,5}`, both balanced placements, including
`gap >= L/(2b)`, `gap > 2 eta`, `gap/2 > eta`; it also reproduces the
note's exhaustive census of 2,698 `(sum u, sum v)`-collisions with
distinct diagonals. The theorem needs one class only; no average over
classes is claimed.

## 3. Item 2: SUB-EMP (PASS with wording repair)

### 3.1 Re-proof

For `T_h` (`h` all-ones and `m-h` all-zero reads) every class sum is
`X_J = L h/m` for all `J`. A uniform `s`-subset sees a set of sampled
reads whose conditional law given `H = # sampled ones` does not depend
on `h` (positions of the ones are uniform given `H`), so an estimator
with internal coins is a function of `H` and coins. With
`h_2 = h_1 + Delta`, `Delta = floor(2 eta m/L) + 1`, the targets differ
by `> 2 eta`, so the `eta`-good events are disjoint sets of `H`-values.
For any two laws, disjoint events `E_1, E_2` give
`P_1(E_1) + P_2(E_2) <= 1 + TV`, hence success `>= 1-delta` on both
forces `TV(Hyp(m,h_1,s), Hyp(m,h_2,s)) >= 1 - 2 delta >= 7/8`.

Under the hypothesis `(1/s - 1/m)(L/eta)^2 -> infinity` the normalised
mean shift tends to zero: with `p -> 1/2`,
`shift = (s Delta/m)/sqrt(s p(1-p)(m-s)/(m-1))` and
`shift^2 * (1/s-1/m)(L/eta)^2 = 16 (m-1)/m` up to the floor in
`Delta`, so `shift -> 0`. Hence `TV -> 0`, contradiction.

### 3.2 Is the local limit theorem used where it holds?

The named import (Hájek's finite-population local CLT in the
total-variation form) is invoked **only** in the regime
`min(s, m-s) -> infinity`, where `p -> 1/2`, the variance
`s p(1-p)(m-s)/(m-1) -> infinity`, and the lattice span is 1: these are
exactly the conditions under which the hypergeometric mass function is
uniformly close to the scaled normal and `TV` between each
hypergeometric and its normal limit vanishes; the two normals then have
means differing by `o(sigma)` and variances in ratio `1 + o(1)`, so
their `TV` vanishes. In the edge regimes (`s` bounded or `m-s`
bounded) the proof uses a coupling instead: with nested ones-sets and a
shared subset, the counts differ only if the subset meets the `Delta`
changed positions, so `TV <= s Delta/m` (respectively
`(m-s) Delta/m` via the complement), and both tend to zero. The CLT is
therefore not stretched beyond its regime; it remains a named standard
import, not proved here.

### 3.3 Exact checks

My checker recomputes the four failure probabilities quoted in the
note (`188/323`, `203/323`, `188/323`, `170/261`), the exact
hypergeometric `TV` against the coupling bound `s Delta/m`, the exact
identity `shift^2 * condition = 16 (m-1)/m` at branch scale, and that
the condition can exceed 1 (checked at `L = 10^12`): the asymptotic
statement is a limit, and at `L = 5001` the limit is not yet in force.
This is why the theorem's "for all sufficiently large `L`" wording
matters.

### 3.4 Repair

The sentence "Equivalently, any such estimator must have
`1/s <= 1/m + O((eta/L)^2)`" is a logical conversion that is valid
eventually in `L` (contrapositive along subsequences), not literally
equivalent for every `L`. Repaired to say so (commit `7362f4b5`). No
other change.

## 4. Item 3: SUB-POP (PASS with repair)

### 4.1 Exact re-derivation of `s_0`

`eta = 3/(20b)`, `eta^2 = 9/(400b^2)`, `eta/3 = 1/(20b)`. Bernstein
(I-BERN) with `M_0 = L` and the note's `sigma^2 = 1000L` (it uses
`Var <= 500L <= 1000L`) gives per class

```
Pr[|Xbar_J - mu_J| > eta] <= 2 exp(- s eta^2 / (2L(1000 + eta/3)))
                            = 2 exp(- s * 9 / (800 b^2 L (1000 + 1/(20b)))).
```

Union over `M <= L` classes: it suffices that
`9s/(800 b^2 L (1000+1/(20b))) >= (u+5) ln 2 + ln L`. For `u >= 3` and
`L > 5000` (`ln 2 < 7/10`, `ln L > 17/2`; certified exactly in the
author's verifier [G] and re-used here as an import of the audit), the
right side is `<= 2(u + ln L)`. Hence

```
s >= (1600 b^2 (1000+1/(20b))/9) L (u+ln L)
  and 1600*(1000+1/(20b)) <= 1600*1000.05 = 1600080,
so s_0 = ceil((1600080/9) b^2 L (u + ln L)) suffices.
```

`(1600080/9)/10^7 = 0.017778 < 0.018`, so `s_0 <= 0.018 n0 + 1`. At the
normalised per-read FFT cost `L log_2 L` the total is
`s_0 L log_2 L <= n0 L` whenever `(1600080/9) log_2 L <= 10^7`
(ignoring the ceiling), i.e. `log_2 L <= 10^7 * 9 / 1600080 = 56.25`;
so `L <= 2^56` suffices and `2^57` fails:
`1600080*56/9 = 9,956,053.33 <= 10^7` and
`1600080*57/9 = 10,133,840 > 10^7`. My checker verifies every step with
`Fraction`s (exponent identity, `s_0 >= s_required`, the `0.018`
bracket, and the threshold).

### 4.2 Is "`O(n0 L)` via per-read FFT for `L <= 2^56`" honest against the scope lock?

It is a **bounded-`L` statement**, not an asymptotic `O(nL)` result and
not an amortisation across reads:

- each read pays its own FFT, `Theta(L log L)`; nothing is shared or
  amortised between reads;
- hence the total is `Theta(n0 L log L)` as `L -> infinity`, a `log`
  factor above the #506 target `O(nL)`;
- `L <= 2^56` is a constant-factor statement in a normalised cost
  model: it says the constant `10^7` in `n0` is larger than
  `(1600080/9) log_2 L` up to `L = 2^56`. The #506 scope lock asks for
  worst-case `O(nL)` asymptotically in `L`, which this does not give.

Audit observation (not a claim of the audited note): the `2^56`
boundary is an artefact of the conservative `500L <= 1000L`
substitution. With the imported `Var <= 500L` directly, the Bernstein
constant is `800080/9` instead of `1600080/9`, and the same arithmetic
gives the threshold `log_2 L <= 112`
(`800080*112/9 = 9,956,551.1 <= 10^7`,
`800080*113/9 = 10,045,448.9 > 10^7`). Still bounded-`L`; the
qualitative judgement does not depend on the constant.

The note already said this in its "Honest scope" clause (ii), but the
verdict-table row and the gap-map O3 entry said "`O(n0 L)` ...
unconditionally via per-read FFT for `L <= 2^56`", which can be read as
closing the time bound. Repaired in both places (commits `7362f4b5`,
`82cdabd3`) to say bounded-`L`, asymptotically `Theta(n0 L log L)`, not
a closure. The `s_0` statement itself is correct.

### 4.3 What `mu_J` would need from the certificate, and EQUIV-BLOCK

`mu_J = E[Y_J]` is a population quantity depending on the unknown truth
(molecule, `h`, `B`) and on the read law. The audited `R1 (3C)`
certificate (I-ETA) is stated for the empirical `X_J`: stage 1 takes
`argmax_J X_J`, stage 2 refines inside the class, with gaps
`>= (3/5)/b_max` (I-GAPR), and its `(P-complete)`/`(P-sound)` clauses are
proved for `X_J`. A population certificate on `mu_J` would need at
least:

1. **A population gap.** For every admissible truth, with `J*` the
   class of the spike lag,
   `mu_{J*} - max_{J != J*} mu_J >= gamma` for some `gamma > 2 eta`
   (`eta = 3/(20b)`). The audited gap is combinatorial for `X_J` per
   read profile; a gap for `X_J` does not imply one for `E[X_J]`
   (the argmax of the expectation is not the expectation of the
   argmax). This needs a fresh statistical proof under the 5%
   substitution law, uniform in `h >= L` and `B >= L`.
2. **Population `(P-complete)`.** The gates evaluated on `mu_J` must
   select the same class, with constants independent of `h` and `B`
   (the estimator knows neither).
3. **Population `(P-sound)`.** Whenever the gates report a class, it
   must contain the spike lag for the true molecule, for every truth,
   with failure at most `2^{-(u+4)}`; this combines the population
   soundness argument with the `eta`-estimation error of SUB-POP.
4. **The same read budget.** SUB-POP needs `s_0 <= 0.018 n0 + 1`
   reads, so the `n0` allocation is not an obstacle.

**Consistency with EQUIV-BLOCK.** EQUIV-BLOCK is an all-inputs, exact,
worst-case equivalence between `BLOCK-SUM(b,B0)` and `BIN-CORR`. A
population certificate is a read-law (average-case) statement about
expected class means; it is not an instance of `BLOCK-SUM`, so it does
not contradict EQUIV-BLOCK, and the blocksum note's §2.4 explicitly
leaves average-case algorithms open. Conversely EQUIV-BLOCK gives no
help: estimating `mu_J` still requires `Y^(r)_J` per read, i.e.
`BLOCK-SUM` per read (EQUIV-strength, open) or FFT at `Theta(L log L)`.
A population certificate would not yield a linear-time `BIN-CORR`
algorithm, because it never computes exact class sums for arbitrary
reads. The bridge is therefore consistent with EQUIV-BLOCK, but it
bypasses neither the per-read core nor the `log` factor.

### 4.4 Repair

Audit repair R-SP: the definition of `H_SUM^eta-avg` now records that
SUB-POP meets its `O(n0 L)` cost clause only conditionally on per-read
`O(L)` block sums, or as a bounded-`L` FFT statement; the verdict-table
row and the gap-map entry say bounded-`L` and `Theta(n0 L log L)`
asymptotically. The statistical theorem (reads estimate `mu_J` within
`eta`) is unchanged and correct.

## 5. Item 4: SIGN (PASS)

Re-proved. With independent Rademacher `eps_r` used in both
`V~ = sum_r eps_r v^(r)` and `U~ = sum_r eps_r u^(r)`:

```
E[A~(s)] = sum_t sum_{r,r'} E[eps_r eps_{r'}] v^(r)_t u^(r')_{t+s}
         = sum_t sum_r v^(r)_t u^(r)_{t+s} = D(s),
```

so the sketch is unbiased for the diagonal. On the all-ones tuple
`v^(r) = u^(r) = 1^L`, hence `V~ = U~ = S 1^L` with `S = sum_r eps_r`,
`A~(s) = L S^2`, and `X~_J = L Z/m` with `Z = S^2` for every class.
`E Z = m`, `E Z^2 = 3m^2 - 2m`, so `Var(Z/m) = 2 - 2/m` and the
single-sketch variance is `L^2 (2-2/m)`. For `K` averaged sketches,
`mu_4 = E[(Z/m-1)^4] <= 124` and `E W_K^2 = mu_4/K^3 + 3(K-1) sigma^4/K^3 <= (mu_4 + 3 sigma^4)/K^2`,
while `E W_K = sigma^2/K >= 1/K`; Paley–Zygmund gives
`Pr[W_K > E W_K/2] >= (1/4)(E W_K)^2/E W_K^2 >= 1/544`, and on that
event the error `L sqrt(W_K) > L/sqrt(2K)` exceeds `eta` iff
`K < 200 b^2 L^2/9`. For every fixed `K` this holds for all large `L`.
My checker re-verifies unbiasedness over all sign vectors on
non-trivial tuples, the mean/variance, `mu_4 <= 124`, the
Paley–Zygmund ratio for `K in {1,2,3,5,8}`, and the exact failure
frequencies `1/2` at `(6,4,1)` and `1` at `(8,8,1)`, `(8,6,2)`.

## 6. Item 5: REPLICATION (PASS)

Re-proved. Feed `k` copies of a read `u` of length `Lambda` and `m-k`
zero reads. Zero reads contribute `0`, each copy contributes
`S_J/|J|`, so `X_J = (k/m)(S_J/|J|)` exactly. From
`|X~_J - X_J| <= eta` and `|J| <= b`:

```
| (m|J|/k) X~_J - S_J | <= m|J| eta / k <= 3m/(20k),
```

which is `< 1/2` iff `k > 3m/10`, so rounding recovers the integer
`S_J`; at `k <= 3m/10` the interval has width `>= 1` and no rounding rule
is certified. The cost of one call is `O(m Lambda)` whatever `k` is, so
the `Theta(n0)` factor per recovered read is unchanged. This is
sharpness *of the replication pattern*, not a lower bound on
`H_SUM^eta`; non-replication reductions remain open. My checker
verifies the threshold equivalence for all `m <= 2000`, the two-integer
ambiguity at `k = 3m/10`, and the `m`-copies identity.

## 7. Item 6: NO-LINAGG (PASS)

Re-proved. AGG-INSUFF gives two tuples with identical `(U,V)` and a
class `J` with `|X^A_J - X^B_J| >= L/(2b)`, while the audited gate gap
is `(3/5)/b_max >= (3/5)/b` (I-GAPR). Since `L/(2b) > (3/5)/b` for
`L > 6/5`, no single `(U,V)`-value can lie within `gap/2` of both class
sums, so no `(U,V)`-gate computes `X_J` to the certificate's accuracy on
all inputs. This is exactly the theorem's stated form.

Scope remark (not a repair): the theorem rules out `(U,V)`-gates
computing `X_J` values. It does not by itself rule out every conceivable
`(U,V)`-based *decision* for the argmax class, since the two tuples
might share the argmax; no such decision procedure is known either, and
the note does not claim one. The diagonal `D = sum_r R^(r)` does
aggregate linearly over reads and is the certificate's read-linear core;
computing it per read is `BLOCK-SUM` (EQUIV-strength by the audited
EQUIV-BLOCK), sandwiched by (I-SANDWICH) at the `Theta(n0)` factor.

## 8. Item 7: openness and the gap-map O3 entry (PASS with repair)

The note's verdict table says `H_SUM^eta` computability in `O(n0 L)` is
**OPEN**, no algorithm is exhibited for the all-inputs hypothesis and
no general lower bound is proved; §6 says the same; the gap-map O3
entry says `H_SUM^eta` remains **OPEN** and "no leaf changes status;
O3 stays OPEN". These are correct: nothing in the note proves
`H_SUM^eta`, a word-RAM lower bound, or milestone completion.

One overclaim was repaired: the title's "does not buy linearity" reads
as a negative theorem, while the note itself leaves linearity open
(and SUB-POP buys a constant factor under population semantics). It
now reads "buys no proved linearity" (commit `7362f4b5`). The gap-map
FFT phrase was repaired as described in §4.2 (commit `82cdabd3`).
`O3` remains OPEN: the `R1 (3C)` slice still needs `(P-complete)` plus
the slice certificate, and `H_SUM`/`H_SUM^eta` remain open.

## 9. Repairs applied

Signed commits on `research/506-s50-hsumn0audit-20261215`:

- `205d7024`, `71e536f1` — independent exact checker
  [verify_506_x10_r1_hsum_n0_audit.py](verify_506_x10_r1_hsum_n0_audit.py)
  (174,321 checks; [J] added in the second commit).
- `7362f4b5` — audited note: EQUIV-BLOCK/QS/IM import statuses updated
  to audited (as requested by the packet), bounded-`L` FFT scope in the
  verdict row and the `H_SUM^eta-avg` definition (R-SP), title repaired,
  SUB-EMP "Equivalently" qualified.
- `82cdabd3` — gap map O3 entry: bounded-`L` FFT scope and the
  `500L <= 1000L` observation; `O3` stays OPEN.
- This audit note (branch tip).

No repair changes a mathematical conclusion.

## 10. Finite evidence

- Author's verifier: `python3 docs/research/verify_506_x10_r1_hsum_n0.py`
  passes with **52,588** checks (matches the note's claim), ~17 s.
- Independent checker:
  `python3 docs/research/verify_506_x10_r1_hsum_n0_audit.py`
  passes with **174,321** checks, ~7 s: [A] 2,800 tuples for AGG-ID;
  [B] 44 AGG-INSUFF instances plus the 2,698-collision census;
  [C] 28 Bernoulli-lag instances; [D] 16 subsampling instances;
  [E] 18 constant blocks; [F] 39 sketch instances; [G] 6,319
  replication instances; [H] 88 NO-LINAGG instances; [I] 17,700
  partition instances; [J] 2,132 spaced-encoding and QS/IM instances.

The universal statements are judged by proof in §§2–8; the verifiers
check identities, counterexamples and constant comparisons on finite
instances only, and finite checks are evidence for those instances
only.

## 11. Ledger

- **Question.** Is the `hsumn0` note
  [x10-r1-hsum-n0-506.md](x10-r1-hsum-n0-506.md) correct on its seven
  claims (AGG-ID/AGG-INSUFF and the product-of-averages bias; SUB-EMP
  including the local-CLT scope; SUB-POP's exact `s_0` and its
  `O(n0 L)` FFT wording; SIGN; REPLICATION; NO-LINAGG; and the
  openness of `H_SUM^eta` in `O(n0 L)` including the gap-map O3
  entry), at exactly `eps = 1/20` and the `R1 (3C)` slice?
- **Result.** All seven items are correct at their stated scope:
  PASS for items 1, 4, 5, 6; PASS with wording repair for items 2, 3
  and 7. `s_0 = ceil((1600080/9) b^2 L (u + ln L))` is re-derived
  exactly and is sufficient. The per-read-FFT clause is a bounded-`L`
  statement (`L <= 2^56`, normalised model), not an asymptotic
  `O(n0 L)` result and not an amortisation; asymptotically it is
  `Theta(n0 L log L)`. `H_SUM^eta` in `O(n0 L)` remains **OPEN**; no
  lower bound is claimed or proved.
- **Epistemic class.** Research audit note: independent re-derivations
  by the auditor, plus exact finite computation. Not a Lean/kernel
  check. The local limit theorem of SUB-EMP remains a named standard
  import; the population-certificate bridge is a proposed direction,
  not a proof.
- **Assumptions.** The #506 benchmark and scope lock; exactly
  `eps = 1/20`; slice `h = L = B` (`R1 (3C)`); the word-RAM model; the
  audited imports of the note's §1.3 (now including EQUIV-BLOCK, QS,
  IM in their audited/repaired forms); `ln 2 < 7/10` and `ln L > 17/2`
  for `L > 5000` (exact brackets, checked in the author's verifier).
- **Evidence.** §§2–8; the two exact verifiers (52,588 and 174,321
  checks); the audited/re-audited blocksum chain; signed commits
  `205d7024`, `71e536f1`, `7362f4b5`, `82cdabd3`.
- **Failed approaches.** Treating the `2^56` FFT threshold as an
  asymptotic `O(n0 L)` result or as an amortisation across reads
  (refuted by the `Theta(L log L)` per-read cost); treating AGG-INSUFF
  as blocking every conceivable `(U,V)`-based argmax decision (only
  value-gates are blocked); treating a population `mu_J` certificate as
  a bypass of the per-read core (it still needs per-read `Y_J`).
- **Recommended next packet.** (i) The population-certificate bridge:
  prove a `mu_J` gap uniform over truths and population
  `(P-complete)`/`(P-sound)` gates for `R1 (3C)`, which would make
  SUB-POP usable at branch scale; (ii) an average-case `O(L)` per-read
  algorithm for the read law (the only route past EQUIV-BLOCK's
  worst-case statement and the `log` factor), or a proof that none
  exists; (iii) a non-replication reduction `H_SUM^eta -> BLOCK-SUM`
  below `Theta(n0)`.
- **Branch and commit.** `research/506-s50-hsumn0audit-20261215`,
  based on `origin/research/506-s50-hsumn0-20261215` (`4bc789da`)
  with `origin/optimal-noisy` (`e41c997d`) merged in (`ab3d4767`);
  signed commits `205d7024`, `71e536f1`, `7362f4b5`, `82cdabd3` and
  this note's commit; pushed to origin; no merge into `main`; no GitHub
  post.
