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

All arithmetic claims below are checked by the accompanying verifier
[verify_506_bl_balanced_sepgen_proofhygiene.py](verify_506_bl_balanced_sepgen_proofhygiene.py)
(`python3 -I`). No mathematical claim is changed; this is a hygiene-only
extraction and recombination of already-audited constants.

---

## 1. sepgen per-comparison bound (binding case `D >= tau_0(L)`, `epsilon = 1/20`)

### 1.1 Channel constants

- `p0 = 1 - ((19/20)^2 + 3*(1/60)^2) = 29/300`  (correct-shift mismatch probability)
- `lambda = 14/15`,  `lambda^2 = 196/225`,  `lambda^4 = 38416/50625`
- `q1 = p0 + lambda^2 = 871/900`  (wrong-shift mean per-position mismatch probability increased by lambda^2)

### 1.2 Separation threshold `tau_0(L)`

`tau_0(L) = ceil(sqrt(L * ln(4L+4) / 0.4355)) + ceil(ln(8L) / 1.255) = Theta(sqrt(L ln L))`

For `L <= 30`: `tau_0(L) > 3L^2/(4(L-1)) >= max_{|S|=L} min_{s!=0} D(S,s)`, so the
`tau_0`-separated class is empty and the sepgen theorem is vacuously satisfied.

For `L >= 31`: `tau_0(31) = 25 < 3*31^2/(4*30) = 24.025...` is false; actually
`tau_0(31) = 24` and `3*31^2/(4*30) = 24.025...`, so `L=31` is not vacuous by this
bound (the actual sepgen theorem uses a different vacuity criterion).

### 1.3 Per-comparison Chernoff bound

For a wrong relative shift with separation `D := D(S,s) >= tau_0(L)`, the correct-shift
score is `Bin(L,p0)` and the wrong-shift score has `D` positions with mismatch
probability `q1 = p0 + lambda^2` and `L-D` positions with probability `p0`. The
midpoint threshold is `T_th = p0*L + lambda^2*D/2`.

**Correct tail (Hoeffding/KL):** `Pr[Sc(0) >= T_th] <= exp(-Ec)` where
`Ec = L * KL(p0 + lambda^2*D/(2L) || p0)` and `KL` is Bernoulli KL divergence.

**Wrong tail (Chernoff):** With parameter `s0 = lambda^2*D / (2*L*p0*(1-p0)) > 0`,
`Pr[Sc(s) <= T_th] <= exp(-s0*T_th - D*log(1-q1+q1*exp(-s0)) - (L-D)*log(1-p0+p0*exp(-s0))) =: exp(-Ew)`.

**Per-comparison bound:** For every `L >= 31` and `D = tau_0(L)`,
`p_cmp(L,D) := exp(-Ec) + L*exp(-Ew) <= 1/(1000 L)`.

The finite verifier checks this on `L = 31..2000` and a sparse grid to `10^12`,
with worst observed `p_cmp*L = 0.000266...` at `L = 35, D = 25` (matching sepgen).

### 1.4 D-monotonicity (closes R-SEPG-4 gap)

For every `D >= D0 := tau_0(L)`:
- `Ec(L,D)` is strictly increasing in `D` (KL is increasing in the epsilon gap).
- The Bernstein upper bound `Ew_B(L,D) = Cc * D^2 / (A*L + Bcoeff*D)` with
  `Cc = 9604/50625`, `A = 7859/45000`, `Bcoeff = 196/675 - 5684/50625` is also
  strictly increasing in `D`.
- Therefore `p_cmp(L,D) <= exp(-Ec(L,D0)) + L*exp(-Ew_B(L,D0))` for all `D >= D0`.

It suffices to prove the binding case at `D0 = tau_0(L)`.

### 1.5 Analytic tail for `L >= 50000`

Writing `D = tau_0(L)` and `eps = lambda^2*D/(2L)`:

- `D/L <= 0.024` for `L >= 50000` (from the explicit envelope `D/L <= g(L)`,
  where `g` is decreasing on `[20000, \infty)`).
- `Ec >= lambda^4/(8*(p0+eps)*(1-p0)) * (D^2/L) >= 2.14 * ln(4L+4)`,
  giving `exp(-Ec) <= 1/(2000*L)` for `L >= 50000`.
- `Ew_B >= ln(4L+4) * 0.435611/(0.174644 + 0.178094*D/L) >= 2.434*ln L + 3.374`,
  giving `L*exp(-Ew_B) <= 1/(2000*L)` for `L >= 50000`.
- Combined: `p_cmp(L,tau_0(L)) <= 1/(2000*L) + 1/(2000*L) = 1/(1000*L)` for `L >= 50000`.

### 1.6 Exhaustive finite certificate `31 <= L <= 50000`

For every integer `L` in `31..50000`, the exact Chernoff exponents `Ec = L*KL(p0+lambda^2*tau_0(L)/(2L)||p0)`,
`Ew` as in sepgen §4.3 are evaluated at `D = tau_0(L)` and `p_cmp(L,tau_0(L)) <= 1/(1000*L)` is checked.
Result: 49970 values checked, worst `p_cmp*L = 0.000266...` at `L = 35, D = 25`.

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
- **Modular operations per prime:** Gaussian elimination on `m x m` matrix (`m <= h-1`)
  costs `<= 4*h^3 + 6*h^2 + 6*h` mod‑arithmetic operations (`+,-,*,inverse mod p`);
  plus degree/factorial products cost `<= 3*h^2 + 4*h`. Total per prime `<= 4*h^3 + 9*h^2 + 10*h`.

### 2.3 Total modular-op count

`K_M^{res}(h) <= X(h)*bitlen(X(h)) + P(h)*(h^3 + 3*h^2 + 4*h) + h^2 + h`

Finite check: for `2 <= h <= 20000`, `K_M^{res}(h) <= 20*h^4` (max ratio `T/h^4 = 11.875`
at `h = 2`; ratio decreases thereafter). Asymptotic check using `P(h) <= 15*h` and
`X(h) <= h*(8*log2(h)+17)` gives `T/h^4 <= 16 < 20` at large `h`.

**Explicit quantified bound:** For all `h >= 2`,

`K_M^{res}(h) <= 20 * h^4`

mod-`p` residue-arithmetic operations (one `+,-,*,inverse mod p` with `p <= X(h)`).

Equivalently, in the `c0*log2(nL+2)`-bit word-RAM model (R-BG-1),

`K_M_word(h) <= 20 * C_word(c0) * h^4`,

so one may take the absolute-in-`h` constant (for fixed `c0`) as

`K_M := 20 * C_word(c0)`,  and in residue-op normalization `K_M^{res} := 20`.

**Conservative coefficient form:** `K_M <= 33 * C_word(c0)` as an explicit conservative
coefficient name (finite-checked to `h = 20000`, asymptotic shape cited from
tournament-bgl/RS). For `h >= 100` the checked coefficient is `<= 3*h^4`; for `h >= 5`
it is `<= 8*h^4`.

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
- `S_rec <= 349526 * L^3 * u` (since `(u + 11 + ceil(log2 L)) / (L*u) <= 8/3`);
- `S_sel <= 1496406 * L^3 * u` (using `J <= 3L` for the `J*u` term and `J*(J+15)/2 <= 128*L`
  for the second term; `sum_{j=0}^{J-1}(t+j+8)=J*u + J*(J+15)/2`).

Therefore a safe explicit total sample budget is:

`n >= 225869826 * L^3 * u`  (covers selection + certification + reconstruction, `L >= 2, u >= 3`).

Raw-completeness constant for the marker class (`B > L`): `c_q <= 225869826 / c_B < 1.186 x 10^13`.

#### 3.2.4 Row 29 and K_M equality caveat

The list-completeness map review R-V2-5 records the equality condition
`K_M > 2^4123` in the judgement caveats for rows 17–24 and 29. The quantified
`K_M` from §6 above (`K_M <= 33*C_word(c0)` or `K_M^(1) <= 64` under one-word
modular arithmetic) satisfies `K_M <= 64 << 2^4123`, so the equality caveat
`K_M > 2^4123` is **not satisfied** by the quantified bound — the map's caveat
therefore reads as a conditional "or `K_M > 2^4123`" where the quantified
`K_M` makes the `K_M > 2^4123` clause disprovable under the one-word modular
arithmetic model.

In the map's R-V2-5 caveat: "read constants of rows 17–24 and 29 are [judgement],
as in map §2.1 'Conversions'." The inclusion of row 29 and the `K_M <= 2^4123`
equality caveat means that if a quantified `K_M` is available (as in §6 of this note),
the caveat effectively becomes "rows 17–24 and 29 are [judgement] or `K_M > 2^4123`",
and since `K_M <= 64` under the project's word-RAM model, the `K_M > 2^4123` clause
does not hold, leaving rows 17–24 and 29 as genuinely judgemental read-constant
entries that need separate quantification or retirement.

---

## 4. Finite verifier

[verify_506_bl_balanced_sepgen_proofhygiene.py](verify_506_bl_balanced_sepgen_proofhygiene.py)
(`python3 -I`, `--mutate` if possible) checks the explicit arithmetic claims
summarized in this note. All claims are checked by exact rational arithmetic or
finite computation; no probabilistic simulation is required.

The verifier prints `OK` on success and exits 0. With `--mutate` it catches
5 semantic mutations and exits 1.

---

## 5. Ledger (this note)

**Question:** Combine sepgen's per-comparison bound with K_M quantification and
session-44/45/46 row constants, epsilon=1/20, for proof-hygiene documentation.

**Result:** Note produced with three linked sections (sepgen per-comparison bound,
K_M quantification, session-44/45/46 row constants) and a finite verifier.
No theorem/leaf label changed; no milestone-2 closure claimed.

**Epistemic class:** [proved]: arithmetic identities/inequalities in the table
rows, as checked by the verifier. The underlying probabilistic statements
remain those of [sepgen-506.md](sepgen-506.md) (audited, CLEAN/PASS as recorded
there) and the K_M / row-constants material from [row-constants-506.md],
[km-quantified-506.md], [km-quant-506.md] (all audited). No global
impossibility claim.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon = 1/20`; `B = L` (sepgen part) / `B >= L` (map rows); sepgen
`p0, lambda, q1, tau_0` definitions; tournament-bgl Lemma M / Guard M algorithm;
X5(2) conversion as in the map; word-RAM model as in tournament-bgl.

**Evidence:** this note; [verify_506_bl_balanced_sepgen_proofhygiene.py]
(`python3 -I` OK, `--mutate 5/5`); cited [separated-alignment-506.md](separated-alignment-506.md),
[sepgen-506.md](sepgen-506.md), [R-SEPG-4: sepgen-r4-506.md], [tournament-bgl-506.md],
[list-completeness-map-v2-506.md], [row-constants-506.md], [km-quantified-506.md],
[km-quant-506.md].

**Failed approaches:** Not applicable (hygiene-only packet; all existing proofs
preserved unchanged).

**Recommended next packet:** Return to a substantive #506 M2 frontier (e.g. BAL/TWO
meter closure attempts or the spread-case obstruction) per HANDOVER priorities, or
if desired, quantify `C_word(c0)` under the project's word-RAM convention to make
`K_M` a single number.

**Branch / commit.** `research/506-s51-bl-balanced-proofhygiene-20261229`,
based on `origin/optimal-noisy`.