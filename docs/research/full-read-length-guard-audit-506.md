# Independent audit of the `B = L` length-guard note: the proposed guards stand refuted; the front-end normalization needs a repair (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-blsaudit-20261211`, base `origin/optimal-noisy` at
`66928c18`. The audited source is
`docs/research/full-read-length-guard-506.md` with
`docs/research/verify_506_full_read_length_guard.py`, fetched from
`origin/research/506-s49-blsound-20261211` at `f9683f7e`; the audited branch
was not edited. This audit settles no milestone, supplies no estimator, proves
no general lower bound and makes no Lean claim. The auditor wrote neither the
audited note nor its verifier.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Context read on `origin/optimal-noisy` at `66928c18`:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `X1'`-`X10'`, `X5`);
[full-read-dispatch-506.md](full-read-dispatch-506.md) with
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md) (R1,
Branch E, coverage, verdict 19);
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md) (`C_0 = c_q`,
§5.3);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md);
[alignability-split-full-read-506.md](alignability-split-full-read-506.md)
with [alignability-split-audit-506.md](alignability-split-audit-506.md);
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md),
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md),
[r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md); and
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
with [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) for the
spectrum front end.

Companion finite verifier:
[`verify_506_full_read_length_guard_audit.py`](verify_506_full_read_length_guard_audit.py)
(standard library only, written from scratch for this audit, importing
neither the audited verifier nor any other shipped verifier; exact
`Fraction`/integer arithmetic, logarithms only through a rigorous rational
`atanh` bracket). Recorded output in §7.

Labels: **proved** (argument in this audit), **imported** (proved in an
audited note), **verified finite** (exact bounded computation, evidence only),
**open**, **repair** (a statement that needs correction before it can be
used).

## 0. Verdicts

| # | Packet claim / audited item | Verdict |
|---|---|---|
| 1 | Spike lemma; exact-match-count refutation on `A^L C` vs `A^{L-1}C`; `N*(L+1,L,1/8) <= 36 L^5`; imported separation bounds, scope and constants | **PASS** |
| 1a | Lemma 2.1 scope `h,h' <= 2L` and the constants `98/225`, `1/(10L^4)`, `1/(37L^4)` | **PASS** (re-derived) |
| 2 | Empirical order-`L` law / well-supported-window guards: threshold completeness lost at polynomial scale under both truths | **PASS** (for the stated threshold forms `tau <= 1/(2L)`) |
| 3 | Doubled family `A^a C A^b C`: class membership, exact equality of every span-`<= b` marginal with `A^{L-1}C`, and the refutation | **PASS** |
| 4 | Euler branch not (P-sound) for any `C0`; per-branch status table | **PASS with stated repairs** |
| 4a | Lemma 1.1 "population mean `= f_w` for every `h` by stationarity" | **PASS with stated repair**: false for the audited cyclic-index front end (explicit `S in C_506` counterexample with bias `1/50 > 1/(4L)`); true for the placement average, which still carries the audited `14000` constant |
| 4b | Theorem 5 "outputs the wrong **verified** word" | **repair**: state the verifier (spectrum-realization certificate); with an arbitrary fixed verifier the conclusion must be re-examined |
| 4c | Branch table: blocks slice at `C_0 = 2.4 x 10^12`; near-periodic; alignment | **PASS** (one wording qualification) |
| 5 | Open statement `(GUARD)`: exactness, necessity for `X8'` at `B = L`, boundary facts `C_0 = 1` and `C_0 = 6` | **PASS with a stated repair** (not necessary at `B = L`; the boundary facts are not length-blind `O(nL)` instances) |

No central claim of the audited note is a FAIL. The one false intermediate
statement (Lemma 1.1 for the cyclic-index front end at `h > L`) is used in
Theorems 4 and 5; both survive with the placement-average normalization
proved in §4.2, which is the same `O(nL)` estimator up to the averaging
convention.

## 1. Spike lemma, exact-match counts and the polynomial `N*` bound

### 1.1 Spike lemma (audited Lemma 3.1): re-derived, PASS

Statement: for any truth `S` of any length, any window `w in Sigma^L` and `n`
reads,

```
Pr[ exists i : Hamming(Y_i, w) < L/40 ] <= n exp(-L/800),
```

and on the complement `|prod_j M(w_j, Y_{i,j})| <= exp(-0.049 L)` for every
`i`, hence `|p_hat_w| <= exp(-0.049 L)`.

Re-derivation. Condition on the latent start and read window. At coordinate
`j`, if the latent letter equals `w_j` the mismatch probability is
`1/20`; otherwise it is `59/60`. So every coordinate mismatches with
probability at least `1/20`, independently over coordinates. The mismatch
count `J_i` stochastically dominates `Bin(L, 1/20)`; Hoeffding at
`L/40 = L(1/20 - 1/40)` gives `exp(-2L(1/40)^2) = exp(-L/800)`, and a union
over the `n` reads gives the first display. On `J_i >= L/40`, using
`alpha = 59/56` and `|M(a,b)| = 1/56` for `a != b`,

```
|prod M| = alpha^{L-J_i} (1/56)^{J_i} = alpha^L 59^{-J_i}
         <= exp(-L[(ln 59)/40 - ln alpha]),
```

and `(ln 59)/40 - ln(59/56) >= 0.049` is an exact rational-bracket
inequality (my verifier block [B]/[D]: it holds for every `L` and every
`J >= ceil(L/40)`, since the product decreases in `J`). The Hamming
threshold is `L/40`, so the rounding of `L/40` in the finite check is
handled by `J >= ceil(L/40)`. **PASS.**

This lemma is the engine of both refutations in the audited note, and it is
correct. It is a statement about the inverse weights, not about the read
law: even under the truth whose window is `w`, the inverse product is
exponentially small outside a rare near-exact event.

### 1.2 Lemma 2.1 and Theorem 2: scope and constants re-derived, PASS

The audited note proves `N*(L+1,L,1/8) <= 36 L^5` and
`N*(2L,L,1/8) <= 160 L^5`. I re-derived both.

**Lemma 2.1.** For non-rotation class truths `S,T` with `h,h' <= 2L`, put
`g_0 = gcd(h,h')` and `unit = g_0/(h h')`, and let `m >= 1` be the first
marginal order with `D_J != 0`, `D = p_S - p_T`. Then

```
D(q_S,q_T) >= (1/8)(4 lambda^2)^m unit^2 >= (98/225) unit^2.
```

- `D != 0`: same length by the singleton fibre; cross length by
  [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md)
  Proposition 4.1 (audited). This is exactly the proposition the nstar8
  audit passes.
- Every nonzero entry of `D_J` is an integer multiple of `unit`: entries of
  `p_S` are multiples of `1/h`, of `p_T` of `1/h'`, and
  `gcd(1/h,1/h') = g_0/(h h')`.
- Support: nstar6 Lemma 1 (audited, with its one-slice repair) gives
  `|supp D_J| >= 2^m`, so `||D_J||_1 >= 2^m unit`.
- Collapse: nstar6 Lemma 2 / nstar8 Lemma 5.2 gives
  `K^{tensor m} D_J = lambda^m D_J`; the `J`-marginal of the read-law
  difference is `lambda^m D_J`, so its total variation is
  `(1/2) lambda^m ||D_J||_1 >= (1/2)(2 lambda)^m unit`.
- Bretagnolle-Huber (r2 Lemma 2.1, audited): `rho <= sqrt(1 - TV^2)`, so
  `D = -ln rho >= TV^2/2 >= (1/8)(4 lambda^2)^m unit^2`.
- `m >= 1` and `4 lambda^2 = 784/225 > 1` give the second inequality.

The scope is exactly `h,h' <= 2L`, which is what Theorem 2 uses (`B = L+1`
and `B = 2L`). The constant is weaker than nstar8 Theorem 3(M)
(`1/2` instead of `1/8`), which is harmless.

**Theorem 2.** Maximum likelihood over the finite class
`{S in C_506 : |S| <= B}` knows `B`, so it upper-bounds `N*(B,L,1/8)`. For a
fixed truth the estimator errs only if a non-rotation rival has likelihood at
least the truth's; r2 Lemma 2.2 (audited) bounds that probability by
`rho(S,T)^n = exp(-n D(q_S,q_T))`, and a union bound over at most
`sum_{h<=B} 4^h <= (4/3) 4^B` rivals applies.

- `B = L+1`: for `h,h' in {L,L+1}`, `unit >= 1/(L(L+1))` (the worst case is
  `h = L, h' = L+1` with `g_0 = 1`; `h = h'` gives `1/h`). Hence
  `D >= (98/225)/(L^2(L+1)^2) >= 1/(10 L^4)`, the last step because
  `(L+1)^2 <= 4L^2` and `980 >= 900`. With `M <= 2 * 4^{L+1}` and
  `n = 36 L^5`, `nD >= 3.6 L >= (2L+6) ln 2 >= ln(8M)`: the endpoint `L = 2`
  is `7.2 >= 10 ln 2` and the slopes satisfy `3.6 > 2 ln 2`.
- `B = 2L`: `unit >= 1/(4L^2)`, so
  `D >= (98/225)/(16L^4) = 49/(1800 L^4) >= 1/(37 L^4)` (`49*37 = 1813 >=
  1800`). With `M <= 2 * 4^{2L}` and `n = 160 L^5`,
  `nD >= (160/37)L >= (4L+4) ln 2 >= ln(8M)`: endpoint
  `320/37 >= 12 ln 2`, slope `160/37 > 4 ln 2`.

Both inequalities are exact-arithmetic checks (my verifier block [C]). The
remark's general bound `N*(B,L,2^-u) = O(B^4(B+u))` is the same union bound
with `unit >= 1/B^2` and `4^{B+1}` rivals; it is correctly *not* claimed as
`X5(5)`. **PASS.**

One scope remark: `N*` in Theorem 2 is the minimax requirement with a
comparator that knows `B` but not `h`, as composition3 §1.2 defines it. The
ML estimator over the class `|S| <= B` is a legitimate witness, so the upper
bound is an upper bound on that `N*`. No `(US)` or `X5(5)` is used.

### 1.3 Exact-match counts refuted (audited Theorem 3(a)): PASS

Setting `S_1 = A^L C` and `T_1 = A^{L-1}C`, both in `C_506` (verified finite
for `L = 5..10` in my block [G]), the argument is:

- For every truth and every window `w`, `q(w) <= (19/20)^L`, because every
  channel factor is at most `19/20`. `W_{T_1}` has `L` windows, so
  `p := Pr[Y in W_{T_1}] <= L(19/20)^L` under every truth law (my block [E]
  checks this exactly for `L = 5..30` and both one-C truths).
- `N_hit(g)` is `Bin(n,p_truth)`. Total variation between two such binomials
  is at most `n |p_T - p_S| <= n L (19/20)^L` (a per-coordinate coupling).
- Take `n = ceil(C0 N*(L+1,L,1/8))`; by Theorem 2 `n <= 36 C0 L^5 + 1`, so
  the variation is at most `(36 C0 L^5+1)L(19/20)^L -> 0`. The exact ratio
  `((L+1)/L)^6 (19/20) < 1` together with an exact anchor
  (`L^6(19/20)^L < 1/2` first at `L = 795`, my block [F]) proves the limit.
- `n >= C_G L(3+ln L)` eventually, since
  `N*(L+1,L,1/8) >= c_B (L+1)^4 * 3 / L` by `X5(2)`.
- (G-complete) under `T_1` gives acceptance `>= 7/8`; hence under `S_1` it is
  `>= 7/8 - o(1) > 1/8`, violating (G-sound) at the candidate `g = T_1`
  (which is not a rotation of `S_1`).

This is exactly the mechanism of r2-composite-check §4.4(b), which its audit
(verdict 4e) marked FAIL as stated because the comparison `n_q >= C0 N*(B,L)`
was missing. The audited note supplies that comparison at `B = L+1` through
Theorem 2, so the r2 objection does not apply here. **PASS.**

## 2. The order-`L` empirical-law guard (audited Theorem 3(b)): PASS

The guard class is: with
`p_hat_w = (1/n) sum_i prod_j M(w_j, Y_{i,j})` (unbiased for `p_S(w)` at
`h = L`; see §4.2 for `h > L`),
accept `g` iff `max_{w in W_g} |p_hat_w - 1/L| <= tau` with
`tau = tau(L) <= 1/(2L)`; the well-supported count
`#{w in W_g : p_hat_w >= 1/(2L)}` is the boundary case.

Completeness is really lost at polynomial scale, under both truths:

- Under `T_1` (truth length `L`, candidate `g = T_1`), pick
  `w_0 = A^{L-1}C in W_{T_1}`. Acceptance forces
  `p_hat_{w_0} >= 1/L - tau >= 1/(2L)`.
- The spike lemma at `w_0` says that, with probability at least
  `1 - n exp(-L/800)`, `p_hat_{w_0} <= exp(-0.049 L)`. At
  `n = C_G L(u+ln L)` this is high probability, and `exp(-0.049L) < 1/(4L)`
  for large `L` (exponential beats linear; the exact coefficient `0.049` is
  bracketed in my block [B]).
- So (G-complete) fails under `T_1` itself. Under `S_1` the same bound holds
  (the spike lemma is truth-independent), so the well-supported count is
  also `0` with high probability under both truths, after a union over the
  `L` windows.

The scope statement in the audited note is honest and important: an
arbitrary function of the full empirical law is an arbitrary function of the
reads (`K^{tensor L}` is invertible), so no claim is made against adaptive or
likelihood-based guards. Thresholds within `exp(-Theta(L))` of `1/L` are not
covered either. Within the stated threshold class the refutation is
correct. **PASS.**

## 3. The doubled family (audited Lemmas 4.1-4.2, Theorem 4): PASS

Let `8 <= b < (L-2)/2`, `a = 2L-2-b`, `S = A^a C A^b C` (length `2L`) and
`T = A^{L-1}C` (length `L`).

### 3.1 Class membership (Lemma 4.1)

- **Primitive.** Rotate to `C A^b C A^a`, `C`-set `{0,b+1}`. A period `p`
  must map the `C`-set to itself, so `p = 0` or `p = b+1 mod 2L`. For
  `p = b+1`, the second `C` would have to land on a `C`, requiring
  `2b+2 = 0 mod 2L`, i.e. `b+1 = L`, contradicting `b < (L-2)/2`. So `S`
  is primitive.
- **Singleton own-length `L`-fibre.** In the order-`(L-1)` de Bruijn graph,
  `v_0 = A^{L-1}` has `a-L+1` loop edges and one exit. Every other vertex
  occurs exactly once: the one-`C` vertices are
  `A^j C A^{L-2-j}` for `j <= b` (at the second `C`) and for
  `j >= L-2-b` (at the first `C`), disjoint because `b < L-2-b`; the
  two-`C` vertices are `A^j C A^b C A^{L-3-b-j}`, `0 <= j <= L-3-b`. After
  deleting the loops at `v_0` the graph has outdegree `1` and as many edges
  as vertices, and `S`'s own traversal is a covering closed trail visiting
  `v_0` only at its ends; a functional digraph with such a trail is a simple
  cycle. Hence every Euler circuit spells the same cyclic word, and the
  loops, inserted at the unique visit, are consecutive. So the fibre is
  singleton.

The finite Euler enumerations in the audited verifier (six `(L,b)` pairs) are
evidence, not proof; my own independent enumeration (block [G]/[H]) agrees at
`(19,8), (21,8), (23,9), (25,8)`. The proof above is the general argument.
**PASS.**

### 3.2 Span-`<= b` marginal equality (Lemma 4.2)

For a pattern on offsets `O subseteq [0,D]`, `D <= b`, normalized by `h`:

- some specified letter is `G` or `T`: count `0` in both;
- at least two specified `C`s: a `C`-`C` distance `<= D <= b` would be needed,
  but the `C` spacings in `S` are `b+1` and `a+1`, both `> b`, and `T` has one
  `C`; count `0` in both;
- exactly one specified `C`: the start is forced to `C-position - i_1` for
  each `C`; all specified `A`-neighbours exist because every `A`-run has
  length at least `b >= D` in `S` (the minimum of `a` and `b` is `b`) and
  `L-1 >= D` in `T`. Count `c` and normalized `c/h = 1/L` in both;
- no specified `C`: a start is bad iff some specified offset hits a `C`;
  each offset has exactly `c` bad starts, and the bad sets are disjoint
  (a `C`-`C` distance `<= D <= b` again). Good count `h - c r`, normalized
  `1 - r/L` in both.

For pair lags `1 <= d < L`, the pair law is determined by `c/h = 1/L` and
the `(C,C)` frequency. That frequency is `0` in `T`, and in `S` it is
`1/(2L)` at `d = b+1` (a single ordered `C`-pair out of `2L` starts) and `0`
otherwise (`a+1 > L`). My block [H] checks exactly this, including the value
`1/(2L)`; I initially mis-counted it as `1/L` and the exact enumeration
confirms the audited note.

Hence every noisy marginal of span `<= b` is equal (`K^{tensor |O|}` applied
to equal clean marginals), in particular all `k`-mer laws for `k <= b+1`,
all letter counts, and all pair marginals at lags `d != b+1`. **PASS.**

### 3.3 What this refutes (Theorem 4)

Fix `k` or `D`. Choose `b >= max(8, k-1, D)` and `L > 2b+2`. At
`n >= C0 N*(2L,L,2^-u)` with `u = 3`, `X5(2)` gives
`n/L >= const * C0 L^2 -> infinity`, so the fixed-order estimators
concentrate at their population values (Lemma 1.1, with the normalization
repair of §4.2 below). The population values under the long truth `S_{L,b}`
equal those under the candidate `T`, and under `T` they are the candidate's
own values. Therefore:

- every fixed-order spectrum-integrality guard `INT_k` accepts `T` under
  `S_{L,b}` with probability tending to `1`;
- every fixed-span pattern guard `PAT_D` does the same;
- every fixed-lag pair guard does the same (a pair at lag `d` has span `d`,
  and `b >= d` was chosen, so `d != b+1`).

This violates (G-sound) for every fixed `C0` (the candidate `T` is not a
rotation of the length-`2L` truth), while (G-complete) can be calibrated at
the `B = L` count. What is **not** refuted: adaptive guards whose statistic
depends on `b`, likelihood-based guards, and branch-coupled abstention. The
audited note says this in its Limitations. **PASS.**

## 4. The Euler branch and the branch table: PASS with repairs

### 4.1 The mechanism of Theorem 5

At `b = 8`, `S = S_{L,8}` has length `2L`, and by Lemma 4.2 its `9`-mer law
equals `T`'s. If the front end estimates the clean `9`-mer frequency vector,
then `L` times the estimate is the integer vector `D(T)` (since
`D(S) = 2D(T)`), the rounded spectrum is `T`'s, `T` is R1 at `k_s = 9` for
`L >= 10` (dispatch §3.3, audited) and hence rigid (dispatch Theorem A), so
the Euler branch outputs the unique class `[T]`. Since `|T| = L < 2L = |S|`,
`T` is not a rotation of `S`. This is a genuine cross-length failure of the
Euler branch: the front end rounds to counts of total `L`, and under the
long truth those counts are a short word's.

I verified the combinatorial ingredients at `L = 19`: `D(S) = 2D(T)`
exactly, `T` is R1, and the `9`-spectrum of `T` has the single Euler class
`[T]` (block [J]). The argument is correct for `L` large enough that
`C0 N*(2L,L,1/8) >= 14000 L(3+ln L)`, which holds since
`N*(2L,L,1/8) >= c_B (2L)^4 * 3/L`.

### 4.2 Repair: the front-end mean at general `h`

The audited note's Lemma 1.1 says: "the population mean of the sliding
statistic is the clean `k`-window frequency `f_w = c_w(S)/h` for every `h` by
stationarity", and cites the audited `h = L` front end for `k = 9`.

This is not correct for the audited front end as defined in
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) §4.1:
`T_{t,c}(Y) = (1/L) sum_{x in Z_L} prod_i M(c_i, Y_{x+t_i})`, with `x` and the
offsets read cyclically on the read. At `h = L` the cyclic read indices are
the true circular positions of `S`, so `E T = D/L`. At `h > L` they are not:
index `(x+t) mod L` corresponds to global position `r + ((x+t) mod L)`, which
differs from `r+x+t` by a multiple of `L`.

Exact counterexample (my block [K]): `L = 20`, `k = 9` (so `L >= 2k`),

```
S = ACCCCCAACACACCAACCCCCAACCAACCCCCACCAACAA,
c = CAACCCAAC.
```

`S` is primitive with a singleton `20`-spectrum fibre, so `S in C_506(20)`
(both my Euler enumeration and the audited verifier's enumerate one class);
`c` does not occur in `S` at all (`D_c(S) = 0`), yet the cyclic-index mean is
`1/200`, not `0`. The same `S` with `c' = AACCCCCAA` has cyclic mean `3/100`
against `D_{c'}(S)/h = 1/20`, a discrepancy `1/50 > 1/(4L) = 1/80`: the
concentration inequality of Lemma 1.1 around `f_w` at `eps = 1/(4L)` fails
outright for the cyclic-index statistic, not merely at a boundary.

The repair is to define the guard's estimator as the placement average

```
f_hat_w = (1/n) sum_i (1/(L-k+1)) sum_{x=0}^{L-k} prod_j M(w_j, Y_{i,x+j}),
```

and analogously for patterns of span `D` with `L-D` placements. Then, for
every `h` and every `S` (not only `C_506`),

```
E f_hat_w = c_w(S)/h = f_w :
```

each global occurrence of `w` is counted in exactly `L-k+1` (read, placement)
pairs, and each read start is uniform over `Z_h`. This is the elementary
stationarity argument the audited note intended. The concentration also
holds: for placements `x,x'` with `|x-x'| <= k-1` the coordinate sets meet, so
`Var(f_hat_w) <= 2k alpha^{2k}/(L-k+1) <= 4k alpha^{2k}/L`, which is at most
`V_9/L = 81 alpha^{18}/L`; `B_1 = alpha^9` is unchanged, so the audited
constant `8C_B <= 14000` and hence the `14000 L(u+ln L)` count still apply.
For patterns the same computation gives `O((D+1) alpha^{2(D+1)}/L)`. With
this normalization Lemma 1.1 is correct, and Theorems 4 and 5 go through.
The `h = L` audited front end is the cyclic special case, also unbiased, with
a slightly larger variance constant; the two estimators differ but the
audited `14000` dominates both. **Repair, not a refutation of the theorems.**

### 4.3 Repair: what "verified" means in Theorem 5

Definition V lets a branch choose any fixed `O(nL)` verifier. Branch E as
defined in dispatch §6 outputs the unique rotation class of the estimated
spectrum; the natural certificate is the estimated spectrum plus the Euler
circuit, and the natural verifier checks that the candidate's exact
`k_s`-spectrum equals the estimated one. Under `S_{L,8}` the estimate is
`D(T)`, so `[T]` passes and is returned. If instead the verifier were
strengthened to reject a candidate whose read likelihood is poor, the
statement "returns the wrong verified word" would need a new argument: under
the truth `T` the same verifier must still accept `T` for (P-complete), but
under `S_{L,8}` it could reject. The audited note's conclusion is therefore
established for the spectrum-realization verifier (and for any verifier that
accepts every word realizing the estimated spectrum), not for an arbitrary
Definition-V verifier. This is a statement-level repair.

### 4.4 The branch table

- **Blocks ACAG.** `C_0 = c_q = 24000/10^-8 = 2.4 x 10^12`: correct (my block
  [L]; blocks note §5.2 and audit §5.3, which passes the slice with a wording
  repair: the unique passing candidate, if any, is `[S]`, otherwise the
  branch abstains). The `|S| > L` part remains open; no counterexample is
  constructed here either.
- **Near-periodic.** The row is accurate: `H_q` is the total-defect-1 class
  (restricted range `s <= 16L-3` for (P-complete); the audit marks the full
  Definition-P form FAIL as a range statement), and (P-sound) outside `H_q`
  is open, not refuted. One wording qualification: the note's §1.1 sentence
  "every `B = L` branch proves (P-complete) on its home class" is too strong
  for this branch; the table itself states the restriction.
- **Alignment.** Accurate: promise-correct on `(H)`, `L >= 100`; (P-sound)
  not established; no certificate, so not a Definition-P branch as used
  (dispatch audit verdict 19 says exactly this, "open, not refuted" for
  P-soundness).

**Verdict: PASS with the repairs 4.2-4.3.**

## 5. The open statement `(GUARD)`

### 5.1 Exactness of the statement

`(GUARD)` asks for absolute `C_G, C0` and a randomized worst-case `O(nL)`
word-RAM test `Psi(Y_1..Y_n,g,u)`, `|g| = L`, length-blind, such that for all
`L >= 2`, `B >= L`, `u >= 3`, `S in C_506`, `|S| <= B`:

- completeness on the `h = L` class for the true candidate at
  `n >= C_G L(u+ln L)`;
- soundness at `n >= C0 N*(B,L,2^-u)` in the strong form
  `Pr[exists length-L g : Psi accepts g] <= 2^-u`.

This is a faithful formalization of the missing (P-sound) half for `B = L`
branches. Since `|S| > L` in the soundness clause, no length-`L` `g` can be a
rotation of `S`, so the absence of an explicit "g not a rotation" filter is
immaterial. The strong form is stronger than the fixed-candidate form and is
exactly what a selector needs to avoid a union bound over `4^L` candidates.
The test is required not to see `B`; that is the length-blindness.

### 5.2 Is `(GUARD)` necessary for `X8'` at `B = L`? No.

- At `B = L`, `h = |S| <= B = L` and `h >= L` force `h = L`. The soundness
  clause of `(GUARD)` has hypothesis `|S| > L`, which is empty. Only the
  completeness clause remains, and a branch already has to satisfy that at
  `B = L` (it is `X10'`'s and the selector's `B = L` requirement).
- `X8'` in composition3 is the middle-band branch `H_8 = [6L/5, K)`, which
  contains no length-`L` truth; the `B = L` branch obligation there is
  `X10'`. For either, the `B = L` slice is a statement about the branch's own
  decoder and verifier, not about a long-truth guard. The audited note itself
  says `(GUARD)` is sufficient, not necessary, and that a long-truth guard
  cannot repair missing slice soundness.
- A branch may also be (P-sound) for branch-specific reasons (abstention,
  a stricter verifier), so no form of `(GUARD)` is necessary in general.

### 5.3 Boundary facts

Both citations are correct:

- `B` known, unrestricted work, `C0 = 1`:
  [r2-composite-check-506.md](r2-composite-check-506.md) Theorem 4.1
  (audited PASS). The test runs an optimal `B`-dependent estimator and
  accepts `g` if it is a rotation of its output. With `|S| > L`, any accepted
  length-`L` `g` is automatically not a rotation of `S`, and the event
  implies an estimator error, so the strong form also holds.
- Known pair, `C0 = 6`: r2 Theorem 2.6 / Corollary 2.7 (audited PASS with
  repairs). The Bayes test is an oracle knowing both laws and is not an
  `O(nL)` length-blind guard.

Repair to the wording: these are boundary facts for the statistical problem,
not instances of `(GUARD)`. The `C0 = 1` statement uses a `B`-dependent test
with unrestricted work, and the `C0 = 6` statement is pairwise. The audited
note does say "with `B` known and unrestricted work", but the `(GUARD)` label
should be attached to the fixed-candidate statistical form, not to the
length-blind `O(nL)` statement. **PASS with that repair.**

## 6. What the audit adds to the open map

- `(GUARD)` remains open; nothing in this audit closes it.
- The estimator normalization is now pinned down: the placement average is
  unbiased for every `h` and keeps the audited constant, so both the
  fixed-local refutations and the Euler-branch refutation can be stated
  against a single well-defined `O(nL)` estimator.
- The Euler-branch failure is robust for spectrum-certificate verifiers; a
  branch with a likelihood-based verifier is a different branch (the audited
  note says the same).
- No counterexample is added for the blocks branch on long truths, and none
  for near-periodic slice soundness.

## 7. Finite verifier

`python3 docs/research/verify_506_full_read_length_guard_audit.py`
(standard library only; exact `Fraction`/integer arithmetic, logarithms via
a rigorous rational `atanh` bracket). Recorded output 2026-12-11:

```
[ok] lambda^2 = 196/225 (exact)
[ok] V = E[M^2|match] = 3307/3136 (exact)
[ok] sum_a M(a,A)^2 = 871/784 (exact)
[ok] Hoeffding spike exponent 2(1/40)^2 = 1/800 (exact)
[ok] alpha^9 < 1.7 (exact)
[ok] ln 2 in (0.693147, 0.693148) (rigorous atanh bracket)
[ok] spike coefficient ln59/40 - ln(59/56) >= 0.049 (rigorous bracket)
[ok] Dmin coefficient (1/8)(4 lambda^2) = 98/225
[ok] B=L+1: (98/225)/(L^2(L+1)^2) >= 1/(10 L^4) for L=2..299 (exact)
[ok] B=2L: 49/1800 >= 1/37 (exact)
[ok] B=L+1 exponent: (36/10)L >= (2L+6) ln 2 (endpoint + slope, exact)
[ok] B=2L exponent: (160/37)L >= (4L+4) ln 2 (endpoint + slope, exact)
[ok] for L=2..119 and J=ceil(L/40): |prod M| <= exp(-0.049 L) (exact bracket)
[ok] Pr[Y in W_T] <= L(19/20)^L under A^(L-1)C and A^L C, L=5..30 (exact)
[ok] ((L+1)/L)^6 (19/20) < 1 for L=120..399 (exact)
[ok] exact anchor L=795: L^6(19/20)^L < 1/2, hence for all larger L
[ok] T=A^(L-1)C singleton L-fibre, L=5 (exact finite)
[ok] S=A^L C primitive singleton L-fibre, L=5 (exact finite)
[ok] T=A^(L-1)C singleton L-fibre, L=6 (exact finite)
[ok] S=A^L C primitive singleton L-fibre, L=6 (exact finite)
[ok] T=A^(L-1)C singleton L-fibre, L=7 (exact finite)
[ok] S=A^L C primitive singleton L-fibre, L=7 (exact finite)
[ok] T=A^(L-1)C singleton L-fibre, L=8 (exact finite)
[ok] S=A^L C primitive singleton L-fibre, L=8 (exact finite)
[ok] T=A^(L-1)C singleton L-fibre, L=9 (exact finite)
[ok] S=A^L C primitive singleton L-fibre, L=9 (exact finite)
[ok] T=A^(L-1)C singleton L-fibre, L=10 (exact finite)
[ok] S=A^L C primitive singleton L-fibre, L=10 (exact finite)
[ok] doubled S=A^28CA^8C primitive singleton, L=19 b=8 (exact finite)
[ok] k-mer laws equal for k=1..9, L=19 b=8 (exact counts)
[ok] pair laws equal off lag b+1=9, differ there, CC=1/(2L), L=19
[ok] doubled S=A^32CA^8C primitive singleton, L=21 b=8 (exact finite)
[ok] k-mer laws equal for k=1..9, L=21 b=8 (exact counts)
[ok] pair laws equal off lag b+1=9, differ there, CC=1/(2L), L=21
[ok] doubled S=A^35CA^9C primitive singleton, L=23 b=9 (exact finite)
[ok] k-mer laws equal for k=1..10, L=23 b=9 (exact counts)
[ok] pair laws equal off lag b+1=10, differ there, CC=1/(2L), L=23
[ok] doubled S=A^40CA^8C primitive singleton, L=25 b=8 (exact finite)
[ok] k-mer laws equal for k=1..9, L=25 b=8 (exact counts)
[ok] pair laws equal off lag b+1=9, differ there, CC=1/(2L), L=25
[ok] all span<=8 patterns of size<=3 equal, L=19 b=8 (5989 patterns, exact)
[ok] 9-mer counts of S_{L,8} are exactly twice T's, L=19 (exact)
[ok] T=A^(L-1)C satisfies R1 at k=9, L=19 (exact)
[ok] 9-spectrum of T has the single Euler class [T], L=19 (exact)
[ok] counterexample S is in C_506(20): primitive, singleton 20-fibre (exact finite)
[ok] L=20>=2k: cyclic mean 1/200 != D/h 0, placement mean = D/h (exact)
[ok] same S: |cyclic mean 3/100 - D/h 1/20| = 1/50 > 1/(4L) (exact)
[ok] doubled family L=19 b=8: cyclic front mean = D/(2L) on all 512 A/C 9-mers (exact)
[ok] blocks c_q = 24000/10^-8 = 2.4e12 (exact)
OK: 49 full-read-length-guard audit checks passed
```

Actual run: `OK: 49 full-read-length-guard audit checks passed` (about 3 s).
The computations are evidence for the finite instances; the all-parameter
statements are the proofs in this audit.

## 8. Limitations

- I re-derived the arguments and checked the finite instances; I did not
  re-prove the imported audited facts (nstar6/nstar8 separation, r2
  affinity lemmas, `X5(2)`-`X5(3)`, dispatch Theorem A/B, the front end).
- The `h > L` front-end repair is proved for the placement average; whether
  the cyclic-index statistic is also unbiased on the whole class `C_506` at
  `h > L` is not decided here (it holds on the doubled family at the tested
  instances, and fails on an explicit `C_506(20)` truth, so no general claim
  is made).
- The verifier counterexample `S in C_506(20)` is checked by two independent
  Euler enumerations but remains a finite instance.
- No lower bound, no milestone completion, and no statement outside
  `eps = 1/20` is claimed.

## 9. Ledger

- **Question.** Is the `B = L` length-guard note correct in (1) the spike
  lemma and exact-match refutation with `N*(L+1) <= 36L^5`, (2) the order-`L`
  law refutation, (3) the doubled family and its marginal equality, (4) the
  Euler-branch refutation and branch table, and (5) the `(GUARD)` statement,
  its necessity at `B = L`, and its boundary citations?
- **Result.** Yes for (1)-(3); (4) and (5) pass with repairs. The repairs:
  Lemma 1.1's general-`h` unbiasedness is false for the audited cyclic-index
  front end (explicit `S in C_506(20)`), and true for the placement average,
  which keeps the audited `14000` constant; Theorem 5's "verified" needs the
  spectrum-realization verifier named; `(GUARD)` is not necessary at
  `B = L` (soundness clause empty) and the `C0 = 1`, `C0 = 6` facts are
  statistical boundary facts, not length-blind `O(nL)` instances. The
  blocks slice constant `C_0 = 2.4 x 10^12`, the near-periodic status and the
  alignment status are correctly cited.
- **Epistemic class.** Independent audit: proof re-derivation, exact finite
  arithmetic, source/status reconciliation. No Lean, no new estimator, no
  lower bound, no milestone.
- **Assumptions.** The #506 benchmark and scope lock; exactly
  `epsilon = 1/20`; Definition P/V with `N*` comparator knowing `B` not `h`;
  the audited sources at their corrected statements.
- **Evidence.** `full-read-length-guard-506.md` and
  `verify_506_full_read_length_guard.py` at `f9683f7e` (run: 63 checks
  pass); the context notes listed in the header; and
  `verify_506_full_read_length_guard_audit.py` (49 checks pass).
- **Failed approaches.** Reading Lemma 1.1's "by stationarity" as proved for
  the cyclic-index statistic at `h > L` (false; counterexample found);
  counting the `(C,C)` pair frequency at `d = b+1` as `1/L` instead of
  `1/(2L)` (exact counts give `1/(2L)`, so the audited note is right and my
  first count was wrong); treating `(GUARD)` as necessary at `B = L` (the
  soundness clause is empty there); treating the r2 exact-window-count
  refutation as unconditional (it needs the `X5(5)`-type comparison that the
  audited note now supplies at `B = L+1`).
- **Recommended next packet.** (i) Settle whether the cyclic-index front end
  is unbiased on all of `C_506` at `h > L`, or standardize on the placement
  average everywhere; (ii) prove branch-specific abstention of the blocks
  branch on long truths; (iii) attack `(GUARD)`/(COMP) for length-`L`
  candidates via an `O(nL)` approximate likelihood with uniform fluctuation
  bounds; (iv) in parallel, near-periodic slice soundness remains open.
- **Branch and commit.** `research/506-s49-blsaudit-20261211`; this note and
  `verify_506_full_read_length_guard_audit.py` are committed on it (see the
  branch history). The audited branch
  `research/506-s49-blsound-20261211` at `f9683f7e` was not edited.
