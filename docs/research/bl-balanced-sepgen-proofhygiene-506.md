# sepgen per-comparison bound and K_M quantification, epsilon=1/20
(#506, proof-hygiene note, session-51, 2026-12-29)

Status: **research note, proof hygiene; combines sepgen per-comparison bound
with K_M quantification and session-44/45/46 row constants.** Independently
auditable with finite verifier. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only, exactly `epsilon = 1/20`, primitive circular singleton own-length
`L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`, `n` iid
uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`). No closure claim for milestone 2.

## 0. Overview

This note has three parts:

1. **sepgen per-comparison bound** ( §1–§5 ): The per-comparison wrong-minimizer
   probability `p_cmp(L,D) <= 1/(1000 L)` for `D >= tau_0(L)`, with explicit
   Chernoff exponents, D-monotonicity via Bernstein, analytic tail for `L >= 50000`,
   and exhaustive finite verification for `31 <= L <= 50000`. Vacuous for `L <= 30`.

2. **K_M quantification** ( §6 ): The Lemma M / Guard M constant `K_M` that
   bounds the word operations for the `g in C_506(L)` membership test.
   `K_M <= 33*h^4` modular operations (finite `h <= 20000`), `K_M^(1) <= 64`
   one-word modular ops per `h^4` (conservative), and the guard term
   `17500 k K_M <= 1.44 x 10^8` for `k <= 128`.

3. **Session-44/45/46 rows and row 29** ( §7 ): Explicit read-conversion
   constants from the list-completeness map: separated length certificate,
   bounded-ambiguity certification, gap-elimination markers, and the K_M
   equality caveat.

Arithmetic claims below are checked by the accompanying verifiers
[verify_506_bl_balanced_sepgen_proofhygiene.py](verify_506_bl_balanced_sepgen_proofhygiene.py)
(original, substring/constant-table checks) and
[verify_506_bl_balanced_sepgen_proofhygiene_audit.py](verify_506_bl_balanced_sepgen_proofhygiene_audit.py)
(independent semantic audit: recomputes channel/Chernoff/K_M/row arithmetic and
includes semantic mutations).  No mathematical claim is changed; this is a
proof-hygiene extraction and recombination of already-audited constants.

---

## 1. sepgen per-comparison bound (binding case `D >= tau_0(L)`, `epsilon = 1/20`)

### 1.1 Channel constants

- `p0 = 1 - ((19/20)^2 + 3*(1/60)^2) = 29/300`  (correct-shift mismatch probability)
- `lambda = 14/15`,  `lambda^2 = 196/225`,  `lambda^4 = 38416/50625`
- `q1 = p0 + lambda^2 = 871/900`  (wrong-shift mean per-position mismatch probability increased by lambda^2)

### 1.2 Separation threshold `tau_0(L)`

`tau_0(L) = ceil(sqrt(L * ln(4L+4) / 0.4355)) + ceil(ln(8L) / 1.255) = Theta(sqrt(L ln L))`
(Decimal-verified: the two ceil arguments have no near-integer ambiguity on `31 <= L <= 50000`,
minimum distance `> 10^-7`.)

For `L <= 30`: `tau_0(L) > 3L^2/(4(L-1)) >= max_{|S|=L} min_{s!=0} D(S,s)`, so the
`tau_0`-separated class is empty and the sepgen theorem is vacuously satisfied.
`L = 30` is the last vacuous case (`tau_0(30) = 24 > 3*30^2/(4*29) = 675/29 = 23.275...`).

For `L >= 31`: `tau_0(31) = 24 < 3*31^2/(4*30) = 2883/120 = 24.025...`, so `L = 31`
is not vacuous by this averaging bound (the actual sepgen theorem uses the tau_0
separation condition, not this averaging vacuity).

### 1.3 Per-comparison Chernoff bound

For a wrong relative shift with separation `D := D(S,s) >= tau_0(L)`, the correct-shift
score is `Bin(L,p0)` and the wrong-shift score has `D` positions with mismatch
probability `q1 = p0 + lambda^2` and `L-D` positions with probability `p0`. The
midpoint threshold is `T_th = p0*L + lambda^2*D/2`.

**Correct tail (Hoeffding/KL):** `Pr[Sc(0) >= T_th] <= exp(-Ec)` where
`Ec = L * KL(p0 + lambda^2*D/(2L) || p0)` and `KL` is Bernoulli KL divergence.

**Wrong tail (Chernoff):** With parameter `s0 = lambda^2*D / (2*L*p0*(1-p0)) > 0`,
`Pr[Sc(s) <= T_th] <= exp(-s0*T_th - D*log(1-q1+q1*exp(-s0)) - (L-D)*log(1-p0+p0*exp(-s0))) =: exp(-Ew)`.

**Per-comparison bound (exact Chernoff, binding case):** For every `L >= 31` and `D = tau_0(L)`,
`p_cmp(L,D) := exp(-Ec) + L*exp(-Ew) <= 1/(1000 L)`.

This is checked exhaustively for every integer `L = 31..50000` (true Chernoff exponents,
not the Bernstein upper bound) in the accompanying audit verifier, with worst observed
`p_cmp*L = 0.0002659447321...` at `L = 35, D = 25` (matching sepgen).  The analytic tail
for `L >= 50000` is recorded in §1.5.

### 1.4 D-monotonicity and the Bernstein limitation (R-SEPG-4 context)

For every `D >= D0 := tau_0(L)`:
- `Ec(L,D)` is strictly increasing in `D` (KL is increasing in the epsilon gap).
- The Bernstein exponent `Ew_B(L,D) = Cc * D^2 / (A*L + Bcoeff*D)` with
  `Cc = 9604/50625`, `A = 7859/45000`, `Bcoeff = 196/675 - 5684/50625 = 9016/50625`
  is strictly increasing in `D` (derivative numerator `D(2A*L + Bcoeff*D) > 0`).
- The Bernstein probability bound is valid: `Pr[Sc(s) <= T_th] <= exp(-Ew_B(L,D))`.
  Since `Ew_B` is increasing in `D`, this gives the monotone envelope
  `Pr[Sc(s) <= T_th] <= exp(-Ew_B(L,D0))` for all `D >= D0`.

**Bernstein is not sufficient at the binding point.**  The Bernstein bound
`exp(-Ec(L,D0)) + L*exp(-Ew_B(L,D0))` is `> 1/(1000 L)` for 2638 values of
`L` in `31..2865` (first `L=31`, last `L=2865`, worst ratio `16.716252...` at
`L=38, D0=26`).  Therefore one cannot close the R-SEPG-4 binding case by
substituting Bernstein at `D0`; the exact Chernoff exponent `Ew` is needed.

**Actual closure route (cited).**  The audited note
[sepgen-r4close-506.md](sepgen-r4close-506.md) /
[sepgen-r4close-506-audit.md](sepgen-r4close-506-audit.md) closes the binding
case using the true Chernoff exponent `Ew` exhaustively over `L = 31..50000`
(worst `p_cmp*L = 0.0002659447321...` at `L=35, D0=25`) together with the
analytic tail for `L >= 50000`.  This note's §1.3/§1.6 record that same
exhaustive true-Chernoff certificate.

### 1.5 Analytic tail for `L >= 50000`

Writing `D = tau_0(L)` and `eps = lambda^2*D/(2L)` (and using the Bernstein
probability upper bound `Pr[Sc(s) <= T_th] <= exp(-Ew_B)`; note `Ew_B <= Ew`
in checked ranges, so Bernstein is a valid but weaker probability bound):

- `D/L <= 0.024` for `L >= 50000` (from the explicit envelope `D/L <= g(L)`,
  where `g` is decreasing on `[20000, \infty)`, checked at representative points
  by the audit verifier; `tau_0(50000)/50000 = 0.0239`).
- `Ec >= lambda^4/(8*(p0+eps)*(1-p0)) * (D^2/L) >= 2.14 * ln(4L+4)`,
  giving `exp(-Ec) <= 1/(2000*L)` for `L >= 50000` (since `(4L+4)^2.14 > 16L^2 >= 2000L`).
- `Ew_B >= 2.434*ln L + 3.374` for `L >= 50000` (from the `Cc/(0.4355*(A+Bcoeff*0.024))`
  coefficient, which is `2.4346875... >= 2.434`), giving `L*exp(-Ew_B) <= 1/(2000*L)`
  for `L >= 50000`.
- Combined (Bernstein sufficient in this tail range): `exp(-Ec) + L*exp(-Ew_B) <= 1/(1000*L)`
  for `L >= 50000`.  Direct samples `L=50000,100000,...,10^6` pass with margin
  (audit verifier).  For `31 <= L <= 50000` the exact Chernoff certificate §1.6 is used
  instead, because Bernstein at `D0` is insufficient there (see §1.4).

### 1.6 Exhaustive finite certificate `31 <= L <= 50000`

For every integer `L` in `31..50000`, the exact Chernoff exponents `Ec = L*KL(p0+lambda^2*tau_0(L)/(2L)||p0)`
and `Ew` (mgf/Chernoff, as in sepgen §4.3) are evaluated at `D = tau_0(L)` and
`p_cmp(L,tau_0(L)) = exp(-Ec) + L*exp(-Ew) <= 1/(1000*L)` is checked.
Result: 49970 values checked, worst `p_cmp*L = 0.0002659447321...` at `L = 35, D = 25`.
The audit verifier also records the Bernstein-D0 failure count (2638, `L=31..2865`,
worst ratio `16.716252...` at `L=38`) to prevent regression to the Bernstein-only route.

### 1.7 Vacuity for `L <= 30`

`tau_0(L) > 3L^2/(4(L-1)) >= max_{|S|=L} min_{s!=0} D(S,s)` by the averaging bound.
`L = 30` is the last vacuous case (`tau_0(30) = 24 > 3*30^2/(4*29) = 2700/116 = 23.276...`);
`L = 31` is not vacuous by this bound (`tau_0(31) = 24 < 3*31^2/(4*30) = 24.025...`).

---

## 2. K_M quantification (Lemma M / Guard M constant)

### 2.1 Source and algorithm

[Lemma M of tournament-bgl-506.md](tournament-bgl-506.md) §2: For a circular word
`g` of length `h >= L >= 2`, the test "`g in C_506(L)`" (primitivity + de Bruijn
multigraph + CRT/BEST determinant test mod primes) is decidable in at most `K_M h^4`
word operations. The algorithm:

1. **Primitivity test:** `O(h)`.
2. **Build de Bruijn multigraph** `G_g`: `V <= h` vertices, `h` edges by sorting
   cyclic `(L-1)`-windows, `O(hL log h) <= O(h^3)`.
3. **Sieve primes** up to `X`, doubling `X` until `sum_{p <= X} floor(log2 p) >= need(h)`,
   where `need(h) = 2h + h*ceil(log2 h) + 1`.
4. **For each prime `p <= X`:** compute the Laplacian-minor determinant `t_w(G_g)`
   by Gaussian elimination on the `(V-1)x(V-1)` matrix mod `p`, and the factorial
   products `prod_v (deg^+(v)-1)!`, `prod_x m_x!`; compare.

### 2.2 Quantified bounds

- **Prime threshold:** `X(h) <= 8*(h*log2(h) + 2*h) + 64` for `2 <= h <= 20000`
  (finite check; asymptotic RS envelope gives `X(h) <= h*(8*log2(h)+17)` for `h >= 20000`).
- **Prime count:** `P(h) = pi(X(h)) <= 3*h + 20` for `2 <= h <= 20000` (finite check),
  and `P(h) <= 15*h` for all `h >= 20000` (imported RS envelope).
- **Modular operations per prime:** Gaussian elimination on an `m x m` matrix (`m = V-1 <= h-1`)
  costs `<= h^3` residue-arithmetic operations (`+,-,*,inverse mod p`) by the conservative
  cubic bound `m(m+1)(4m-1)/6 <= m^3` (checked for `1 <= m <= 19999`); plus degree/factorial
  products and comparisons cost `<= 3*h^2 + 4*h`.  Total per prime `<= h^3 + 3*h^2 + 4*h`,
  matching [km-quantified-506.md](km-quantified-506.md) D4.

### 2.3 Total modular-op count

`K_M^{res}(h) <= X(h)*bitlen(X(h)) + P(h)*(h^3 + 3*h^2 + 4*h) + h^2 + h`

Finite check: for `2 <= h <= 20000`, `K_M^{res}(h) <= 20*h^4` (max ratio `T/h^4 = 11.875`
at `h = 2`; the ratio has 14 local increases in this range, so it is not monotone, but the
absolute bound holds). Asymptotic check using `P(h) <= 15*h` and `X(h) <= h*(8*log2(h)+17)`
gives a crude `T/h^4 <= 16 < 20` for large `h` (audit verifier).

**Explicit quantified bound:** For all `h >= 2`,

`K_M^{res}(h) <= 20 * h^4`

mod-`p` residue-arithmetic operations (one `+,-,*,inverse mod p` with `p <= X(h)`).

Equivalently, in the `c0*log2(nL+2)`-bit word-RAM model (R-BG-1),

`K_M_word(h) <= 20 * C_word(c0) * h^4`,

so one may take the absolute-in-`h` constant (for fixed `c0`) as

`K_M := 20 * C_word(c0)`,  and in residue-op normalization `K_M^{res} := 20`.

**Conservative coefficient form:** `K_M <= 33 * C_word(c0)` as an explicit conservative
coefficient name (finite-checked to `h = 20000`, asymptotic shape cited from
tournament-bgl/RS / km-quantified-506.md).  The tighter `N_mod(h) <= 33*h^4` modular-op
bound (max `N_mod/h^4 = 32.1905` at `h=2`; `<= 6.6587` for `h>=5`, `<= 2.6285` for `h>=100`;
finite-checked to `h=20000` by the audit verifier) is the one quoted by
[row-constants-506.md](row-constants-506.md) §B2; `K_M^{res} <= 20*h^4` above is the
coarser sieve+per-prime formula from §2.3.

### 2.4 Guard term consequence

The guard M condition `C >= K_M k / (3 c_B)` specialized to `k <= 16` tournament gives
`C >= 16 K_M / (3 c_B)`. With `1/(3 c_B) < 17500` (exact rational bound),

`C >= 17500 k K_M` suffices. For `k <= 128` and the conservative bound `K_M <= 33*C_word(c0)`,

`17500 * k * K_M <= 17500 * 128 * 64 = 143,360,000 < 1.44 x 10^8`,

which is far below `C_LO(k) = 1.75 x 10^13 k` and far below `2^4123`.

The map's placeholder `K_M = 10^9` is a very loose safe upper bound; the quantified
`K_M <= 33*C_word(c0)` (or `K_M^(1) <= 64` under one-word modular arithmetic) is
the explicit admissible bound.

---

## 3. Session-44/45/46 rows and row 29

### 3.1 Map table of non-explicit rows

The list-completeness map [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
§2.1 states: "The session-44/45/46 notes state their constants only as
`'sufficiently absolute'`." Their raw constants are therefore `[judgement]`, and so
is the `2^20/c_B` estimate, read off `m = 2^18 L^3`, `g = t + 2` there.

| row | note | map `c_q` / budget | source status in map |
|-----|------|---------------------|----------------------|
| `R1` class (A) separated length certificate | [separated-length-certificate-506.md](separated-length-certificate-506.md) | `"about 2^20/c_B"` | session-45 audit |
| `R1` bounded-ambiguity length certificate | [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) | `"absolute"` | session-45 audit |
| `R1`/`R2` gap-elimination markers | [gap-elimination-markers-506.md](gap-elimination-markers-506.md) | `"absolute (n >= C L^3 t, paid by X5(2))"` | session-46 review |
| row 29 | various | `[judgement]` with equality clause `K_M > 2^4123` | R-V2-5 |

### 3.2 Explicit constants extracted from cited notes

#### 3.2.1 Separated length certificate (session-44/45 row)

Source: [separated-length-certificate-506.md](separated-length-certificate-506.md) §§0,3,4
(independently audited session-45; finite verifier present).

The certificate uses `m = 2^18 L^3` extra reads per group and `g = t+2 = u+2` groups,
with one anchor read per group. Guard (G): `(m+1)g <= n1`, `n1 = floor(n/2)`, so it is
enough that `n >= 2*(m+1)*g = 2*(2^18 * L^3 + 1) * (u+2)`.

Using `u+2 <= (5/3)u` (`u >= 3`) and `2^18*L^3 + 1 <= (2^18 + 1/8)*L^3` (`L >= 2`),

`2*(m+1)*g <= 2*(2^18 + 1/8)*(5/3) * L^3 * u = 873813.75 * L^3 * u <= 873814 * L^3 * u`.

The second-block guard is dominated by the second-block generator guard (verified in
the source note). Therefore the algorithmic `B > L` budget is explicit:

`n >= 873814 * L^3 * u`  suffices for (G) and the second-block guard (hence for the
note's estimator on (A), by the note's §4).

Raw-completeness constant (R1, class (A), `h > L`): with `N* >= c_B h^4 u/L`,

`c_q <= 873814 * L^4 / (c_B * h^4) <= 873814 / c_B < 4.586 x 10^10`.

This replaces the map's `"about 2^20/c_B"` (which is `1048576/c_B`): the exact ceiling
from the same `m,g` is `873814/c_B` (tighter). Either is a sufficient absolute constant;
`873814/c_B` is the one forced by the note's written guard.

#### 3.2.2 Bounded-ambiguity length certificate (session-44/45 row)

Source: [bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md) §§3-5
(independently audited session-45; finite verifier present in that note). Fix
algorithm-design constant `1 <= Q <= 6`.

The certification uses `m = C_Q L^3`, `C_Q = 2^28 (Q+1)^2`, `g = u+2`, guard
`(m+1)g <= floor(n/2)`. The same algebra gives:

`n >= 2*(C_Q + 1/8)*(5/3) * L^3 * u`  suffices for the certification guard.

Explicitly:

| `Q` | `C_Q = 2^28 (Q+1)^2` | certification `C_alg(Q)` (`n >= C_alg(Q) L^3 u`) | `c_q(Q) <= C_alg(Q)/c_B` |
|-----|----------------------|----------------------------------------|--------------------------|
| 1 | 1073741824 | 3579139414 | 1.879e14 |
| 2 | 2415919104 | 8053063681 | 4.226e14 |
| 3 | 4294967296 | 14316557654 | 7.514e14 |
| 4 | 6710886400 | 22369621334 | 1.174e15 |
| 5 | 9663676416 | 32212254721 | 1.691e15 |
| 6 | 13153337344 | 43844457814 | 2.301e15 |

(Values are ceilings; verifier [B] checks the exact integer/rational inequalities and the
decimal bounds.)

The note also requires the second-block generator guard, which is dominated by the
certification constant whenever `C_gen` is below the PR-#536 generator constant used
by that note (the source note's §5 asserts this domination as [judgement, cited]).

#### 3.2.3 Gap-elimination markers (session-46 row)

Source: [gap-elimination-markers-506.md](gap-elimination-markers-506.md) §§2-6
(independently reviewed session-46; finite verifier present in that note).

The sample budget components (all disjoint fresh reads) are:

- selection: `S_sel = 32768 * L^2 * sum_{j=0}^{J-1} (t+j+8)`, `J = ceil(log2 K) <= 2*log2(L)+6`, `K <= 33*L^2`;
- certification: `S_cert = (t+4) * 2^14 * V * L^3`, `V = 90*R^2+100 = 5860`, `R=8`;
- reconstruction: `S_rec = 131072 * L^2 * (t + ceil(log2(8L)) + 8)`.

For `L >= 2`, `t = u >= 3`:

- `S_cert = 96010240 * (u+4) * L^3 <= 224023894 * L^3 * u` (since `(u+4)/u <= 7/3`);
- `S_rec <= 349526 * L^3 * u` (since `(u + 11 + ceil(log2 L)) / (L*u) <= 8/3`, using
  `ceil(log2(8L)) = ceil(log2(L)) + 3`);
- `S_sel <= 1496406 * L^3 * u` (using `J <= 3L` and `J*(J+15)/2 <= 128*L` for `L>=2`;
  checked by the audit verifier for `L=2..20000`. Note: the coarse bound `K <= 33*L^2`
  alone gives only `J <= ceil(log2(33*L^2))` which equals `8 > 6` at `L=2`; the exact
  `L=2` count is `K = 20`, `J = 5 <= 6`. The `J*u + J*(J+15)/2` identity is used with
  `sum_{j=0}^{J-1}(t+j+8)=J*u + J*(J+15)/2`).

Therefore a safe explicit total sample budget is:

`n >= 225869826 * L^3 * u`  (covers selection + certification + reconstruction, `L >= 2, u >= 3`).

Raw-completeness constant for the marker class (`B > L`): `c_q <= 225869826 / c_B < 1.186 x 10^13`.

#### 3.2.4 Row 29 and K_M equality caveat

The list-completeness map review R-V2-5 records the equality caveat for rows
17-24 and 29 as: "or row 29's read constant is unquantified / judgement-like
(and the row 29/`...-F` theorem-equality clause is also gated by the same
`K_M <= 2^4123` / judgement caveat as rows 17-24; ...)" (map lines 38/100/297/313/315).

The quantified `K_M` from §2 above (`K_M^(1) <= 64` one-word modular ops per `h^4`
normalization, and conservative `K_M <= 33*C_word(c0)`) satisfies `K_M <= 64 <= 2^4123`
(and `33 <= 2^4123`) under the project's word-RAM convention.  Therefore the
`K_M > 2^4123` disjunct is **false** for this quantified bound; it cannot be used to
justify an equality clause.  This is the opposite direction from "satisfied".

Row 29's read constant is no longer merely judgemental: [monotone-lap-cq-506.md](monotone-lap-cq-506.md)
gives the explicit sufficient formula `C_Q(Q) = 160000 * (8*Q^2*16^Q + 2)`
(e.g. `Q=1: 20,800,000`; `Q=2: 844,800,000`; `Q=6: 295,142,400,000`), audited by
its verifier.  Rows 17-24 remain judgemental read-constant entries unless
separately quantified or retired (this note does not change them).

---

## 4. Finite verifiers

[verify_506_bl_balanced_sepgen_proofhygiene.py](verify_506_bl_balanced_sepgen_proofhygiene.py)
(`python3 -I`, `--mutate`) is the original note-local constant-table checker
(substring/identity checks plus 5 string mutations).

[verify_506_bl_balanced_sepgen_proofhygiene_audit.py](verify_506_bl_balanced_sepgen_proofhygiene_audit.py)
(`python3 -I`, `--mutate`) is the independent semantic audit verifier.  It
recomputes channel identities, tau_0/vacuity boundaries, exhaustive true-Chernoff
`p_cmp(L,tau_0(L))` for `L=31..50000`, Bernstein-D0 failure facts, Bernstein/Ec
coefficients and tail samples, K_M prime-sieve stopping/bounds (`h<=20000`), row
constants, and guard/caveat arithmetic.  With `--mutate` it catches 13 semantic
mutations (bound/formula/constant corruptions) and exits 1.

Neither verifier is a Lean proof and neither closes milestone 2.

---

## 5. Ledger (this note)

**Question:** Combine sepgen's per-comparison bound with K_M quantification and
session-44/45/46 row constants, epsilon=1/20, for proof-hygiene documentation.

**Result:** Note repaired after independent audit (R-BLB1..R-BLB8: tau_0(31)
boundary prose, exhaustive-range claim, Bernstein-vs-exact-Chernoff closure route,
per-prime K_M formula consistency, T/h^4 non-monotonicity wording, J<=3L justification,
row-29/K_M caveat direction, verifier description).  Three linked sections
(sepgen per-comparison bound, K_M quantification, session-44/45/46 row constants)
and two finite verifiers.  No theorem/leaf label changed; no milestone-2 closure claimed.

**Epistemic class:** [proved]: arithmetic identities/inequalities and finite
exhaustive checks as stated and as checked by the audit verifier (true-Chernoff
`L=31..50000`, K_M sieve `h<=20000`, row-constant algebra).  The underlying
probabilistic statements remain those of [sepgen-506.md](sepgen-506.md) and the
cited r4close audit; K_M / row-constants material remains as in
[row-constants-506.md](row-constants-506.md), [km-quantified-506.md](km-quantified-506.md),
[km-quant-506.md](km-quant-506.md) (all audited).  No global impossibility claim.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon = 1/20`; `B = L` (sepgen part) / `B >= L` (map rows); sepgen
`p0, lambda, q1, tau_0` definitions; tournament-bgl Lemma M / Guard M algorithm;
X5(2) conversion as in the map; word-RAM model as in tournament-bgl.

**Evidence:** this note;
[verify_506_bl_balanced_sepgen_proofhygiene.py](verify_506_bl_balanced_sepgen_proofhygiene.py)
(`python3 -I` OK, `--mutate 5/5`);
[verify_506_bl_balanced_sepgen_proofhygiene_audit.py](verify_506_bl_balanced_sepgen_proofhygiene_audit.py)
(`python3 -I` OK, `--mutate 13/13`);
[bl-balanced-sepgen-proofhygiene-audit-506.md](bl-balanced-sepgen-proofhygiene-audit-506.md).
Cited: [separated-alignment-506.md](separated-alignment-506.md),
[sepgen-506.md](sepgen-506.md), [sepgen-r4close-506.md](sepgen-r4close-506.md),
[sepgen-r4close-506-audit.md](sepgen-r4close-506-audit.md),
[tournament-bgl-506.md](tournament-bgl-506.md),
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md),
[row-constants-506.md](row-constants-506.md),
[km-quantified-506.md](km-quantified-506.md),
[km-quant-506.md](km-quant-506.md),
[monotone-lap-cq-506.md](monotone-lap-cq-506.md).

**Failed approaches:** Not applicable (hygiene-only packet; no closure claim).

**Recommended next packet:** Return to a substantive #506 M2 frontier per HANDOVER
priorities (BAL/TWO meter or spread-case obstruction), or quantify `C_word(c0)` under
the project's word-RAM convention to make `K_M` a single number.

**Branch / commit.** `research/506-s51-bl-balanced-sepgen-proofhygiene-audit-20261230`,
based on `origin/optimal-noisy`.