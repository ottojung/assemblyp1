# Full-read `L`-mer multiplicity certificates on `R2_open`: the exact frontier at the explicit pair, and why a kind-refutation is blocked at `N*` (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **research note, partial result, obstruction only.** Session 50,
2026-12-15, branch `research/506-s50-r2full-20261215`, based on
`origin/research/506-s50-r2open-20261215` with `origin/optimal-noisy`
merged in. Exactly `epsilon = 1/20` symmetric substitution throughout; no
other noise rate is considered. No Lean, no manuscript change, no
milestone completion. **No full-read certificate is constructed;
`(P-sound)` for a branch on `R2_open`, `(SUP')`, `X8'`, `O2` and milestone
2 remain open.** Audit repair (2026-12-15,
[r2-full-audit-506.md](r2-full-audit-506.md)): Theorem 3.1 below is stated
in its corrected form; the originally claimed form used the false
inequality `TV <= 1-A^n` (in fact `TV >= 1-A`) and is withdrawn.

This note follows [r2-open-506.md](r2-open-506.md), which proved that
sub-read interfaces cannot be promise-certified and recommended the open
`(SUP)`/`(PSOUND)` direction of
[r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 5.5, i.e. an `O(nL)`
certificate testing the full-read `L`-mer multiplicity structure. It does
**not** construct that certificate. It proves three exact things about the
first adversarial instance (the pair `S`, `T` of
[r2-mass-506.md](r2-mass-506.md) Theorem 4.2, which lies in `R2_open`):

1. a **necessary condition for every branch** (corrected form, Theorem
   3.1): at the pair any branch that is complete on one truth and sound
   against the other needs at least `190` reads at `u = 3` (`333` at
   `u = 4`, `485` at `u = 5`), where `n` counts total reads; compare the
   `345`/`402`/`431` of [r2-open-506.md](r2-open-506.md) Proposition 4.2,
   which count fully-read reads `m` for `m`-full-read interfaces only
   (Corollary 3.2; the two counts are not directly comparable);
2. the **exact multiplicity structure** of the pair: the two `L`-spectra
   agree on `1197` of the `1200` windows and differ on six windows
   `(letter) v (letter)`, the signed difference is `(1/h) R (x) P_v` with
   `rank R = 2`, `max |R| = 196/225`, and `max_y |q_S(y) - q_T(y)|` is
   exactly `(196/225)(19/20)^398/1200 = 9.8830... x 10^-13`
   (Theorem 2.1);
3. the **exact-multiplicity statistic** (reads hashed once as full
   `L`-mers and compared with the candidate's window multiset) has per-read
   `KL` between `S` and `T` bracketed in `(7.30, 7.31) x 10^-12`, so its
   likelihood-ratio test needs at least `1.1 x 10^11` reads at `u = 3`
   (corrected necessary condition), while `880000` reads suffice for the
   optimal unrestricted test (sufficient Bhattacharyya bound): the kind
   is provably more than `1.28 x 10^5` times suboptimal on the pair
   (Theorem 4.1). At `L = 1000` (a second explicit instance, same
   construction) the bracketed `KL` is `1.2587 x 10^-25`, i.e.
   `>= 6.5 x 10^24` reads, and `(Upoly)` at `B = h = 3000` is
   `9.73 x 10^17`, so `max(c_q, C_0) >= 6.7 x 10^6` for the exact-window
   kind there. Growth of this bound in `L` is an estimate (Remark 4.2),
   not proved for general `L`.

What is **not** proved, and why: a refutation of a full-read kind at the
promise scale requires an upper bound on `N*(B,L,2^-u)` at `B > L`
(Sec. 5). The known one, `N* <= 4B^4(B+u)` (imported audited), is too weak
at `L = 400` to force a constant above `1` for the exact-multiplicity kind
(a forced constant of order `10^-5`), and for histogram-ball kinds the
exact obstruction is the total variation / affinity of the read laws
themselves (Theorem 3.1). The positive direction is blocked by the same
support/testing step as [r2-open-wspec-506.md](r2-open-wspec-506.md)
Sec. 5.5.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Companion finite check:
[`verify_506_r2_full.py`](verify_506_r2_full.py) (standard library only;
exact integers and `Fraction`s; every logarithm is a rigorous rational
fixed-point bracket; no floating point in any decision; no random
decisions -- the second long word of Block D is a fixed-seed deterministic
construction; 101 exact checks). It checks the finite instances and exact arithmetic
listed in Sec. 6, and it reads this note and exits nonzero if any number it
computes is not displayed here; it does not check any analytical proof. The
cleanup of the script is recorded in
[r2full-cleanup-506.md](r2full-cleanup-506.md).

## 0. Verdicts, in packet order

| # | Packet item | Verdict |
|---|---|---|
| 1 | A full-read certificate on `R2_open` (or a large subclass) with `(P-complete)` and `(P-sound)`, `O(nL)`, `C` uniform in `B`, estimator not knowing `h` or `B` | **NOT DELIVERED (OPEN).** No certificate is constructed. |
| 2 | Refute a stated kind of full-read `L`-mer multiplicity test with an explicit pair | **PARTIAL.** The exact-multiplicity kind is proved exponentially suboptimal on the explicit pair (Theorem 4.1, corrected constants): at `L = 400` it needs `>= 1.1 x 10^11` reads against a sufficient optimal bound of `880000`, and at `L = 1000` the constants satisfy `max(c_q,C_0) >= 6.7 x 10^6` against `(Upoly)`. The kind is not refuted at `L = 400` (its constant ratio is of order `10^-5`), and no full-read kind is refuted for a constant independent of `L`; that last step is a statement about `N*` upper bounds (Sec. 5). |
| 3 | A progress entry in [m2-gap-map-506.md](m2-gap-map-506.md) Sec. O2 | **DONE** (no closure claim). |

Nothing open is called proved. No general lower bound is claimed: every
negative statement is about a stated interface or statistic.

## 1. Setting, definitions and imports

### 1.1 Benchmark, interfaces, the pair

`C_506 = C_506(L)` is the class of primitive circular DNA words `S` of
length `h = |S| >= L` whose own-length `L`-spectrum fibre is a singleton.
Reads are `n` iid oriented uniform-start length-`L` windows of `S`, each
coordinate independently substituted with probability `1/20`:
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`. Write
`q_S(y) = (1/h) sum_{x in Z_h} prod_i K(S_{x+i}, y_i)` for one read and
`q_S^{tensor n}` for the `n` reads. `N*(B,L,delta)` is the minimax
requirement of [composition3-promise-506.md](composition3-promise-506.md)
Sec. 1.2, whose comparator knows `B` but not `h`.

Definition V (a fixed deterministic `O(nL)` certificate verifier
`VERIFY_u`, no soundness assumed of it) and Definition P (a
promise-certified branch `q = (H_q, N_q, out_q)` with `(P-complete)` and
`(P-sound)`) are ibid. Sec. 3.2 (audited in
[composition3-audit-506.md](composition3-audit-506.md)). The two clauses,
verbatim:

* **(P-complete)** for every `S in H_q`, every `B >= |S|`, every integer
  `u >= 3`, and every `n >= N_q(B,L,u)` with
  `N_q(B,L,u) <= c_q N*(B,L,2^-u)`, `out_q` returns a verified certificate
  for a rotation of `S` with probability at least `1 - 2^-u`;
* **(P-sound)** for every `L >= 2`, every `B >= L`, every `S in C_506`
  with `|S| <= B`, every integer `u >= 3`, and every
  `n >= C_0 N*(B,L,2^-u)`,
  `Pr[out_q returns a verified (g,C) with g not a rotation of S] <= 2^-u`.

The residual band is `R2_open = R2 \ (W_band u H_gamma3)` with
`R2 = {S in C_506 : 6L/5 <= |S| < K}`, `K = ceil(L sqrt(V^L))`,
`V = 3307/3136`, `L >= 400` ([r2-open-506.md](r2-open-506.md) Sec. 1.2).

The pair of [r2-mass-506.md](r2-mass-506.md) Theorem 4.2 is `L = 400`,
`h = 3L = 1200`,

```
S = v AC v GT v CA,        T = v GT v AC v CA,        |v| = 398,
```

with `v = V_BLOCK` carried verbatim in the verifier. Both lie in
`C_506 cap R2_open` at `L = 400` ([r2-open-506.md](r2-open-506.md)
Theorem 2.1, proved from the audited membership `S, T in C_506 cap R2`
plus `dmin <= 2`).

### 1.2 The yardstick, and the only known upper bound

`X5` of composition3 Sec. 4, items 1-4, are audited: `N*` is nondecreasing
in `B`; `N*(B,L,delta) >= c_B B^4 t/L` with `c_B = 1/52500` for `B > L`;
`10^{-8} L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)`. The uniform upper
bound `X5(5)`, `N*(B,L,delta) <= C B^4 t/L` for `B > L`, is **OPEN**.

One weaker upper bound is available and is used below:

**(Upoly)** `N*(B,L,2^-u) <= 4 B^4 (B+u)` for all `B >= L >= 2`,
`u >= 3`. Proved in [psound-wide-506.md](psound-wide-506.md) Sec. 4.1,
Lemma Upoly, modulo `(N8-5.1)`, `(N8-5.2)`, `(N8-4.1)` (all audited PASS in
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md)), and
independently audited PASS with repair `R-W4` in
[psound-wide-audit-506.md](psound-wide-audit-506.md) Sec. 4.1 (the
same-length `p_S != p_T` step is immediate from the singleton-fibre
definition). It is a union bound for the `B`-knowing ML comparator over at
most `4^{B+1}` rotation classes, using `TV(q_S,q_T) >= 14/(15 B^2)`.

### 1.3 Imports, with status

* Definitions V/P, the benchmark, `N*`, `X5(1)-(4)`:
  [composition3-promise-506.md](composition3-promise-506.md) Sec. 1, 3.2,
  4 (**audited**).
* The pair `S`, `T`, its membership `S, T in C_506 cap R2` and the six
  differing windows: [r2-mass-506.md](r2-mass-506.md) Theorem 4.2
  (**audited**, [r2-mass-audit-506.md](r2-mass-audit-506.md)).
* `S, T in R2_open` at `L = 400`: [r2-open-506.md](r2-open-506.md)
  Theorem 2.1 (**proved there** from the audited membership and exact
  `dmin`).
* The per-read blindness at extent `<= L-1` and the extent-`L` sharpness:
  [r2-mass-fp-506.md](r2-mass-fp-506.md) Sec. 4.1-4.2 (**audited** with
  repair `R10`).
* `(Upoly)`: [psound-wide-506.md](psound-wide-506.md) Sec. 4.1
  (**audited PASS**, with the nstar8 imports).
* The `m`-full-read frontier: [r2-open-506.md](r2-open-506.md)
  Proposition 4.2 (**proved there**).

### 1.4 Elementary inequalities used

For two probability laws `p`, `q` on the same finite set, with
`TV = (1/2)||p-q||_1`, affinity `A = sum_y sqrt(p(y) q(y))` and
Bhattacharyya divergence `D_B = -ln A`, and Chernoff information
`C = max_{t in [0,1]} -ln sum_y p(y)^t q(y)^{1-t}`:

* `1 - TV <= A` (because `min(p,q) <= sqrt(pq)`); hence
  `D_B <= -ln(1-TV)` (the function is increasing). Note the direction:
  `TV >= 1-A`; the reverse inequality `TV <= 1-A` is false in general
  (audit Block E);
* `H^2 := sum_y (sqrt p - sqrt q)^2 = 2(1-A)`, `TV^2 <= H^2` (Cauchy-Schwarz
  as in [psound-wide-506.md](psound-wide-506.md) Sec. 4.1), and
  `C >= D_B = -ln(1-H^2/2) >= H^2/2 >= TV^2/2`;
* for any event `E`, affinity increases under the binary coarse-graining
  (Cauchy-Schwarz on each bin: `sum_{E} sqrt(pq) <= sqrt(p(E)q(E))`), so
  with `a = Pr_p[E]`, `b = Pr_q[E]`,
  `A(p,q) <= sqrt(ab) + sqrt((1-a)(1-b))`. If moreover `a >= 1-eps` and
  `b <= eps` with `eps <= 1/8`, the right side is at most
  `2 sqrt(eps(1-eps))`: writing `sqrt(ab)+sqrt((1-a)(1-b))` as the dot
  product of the unit vectors `(sqrt a, sqrt(1-a))` and
  `(sqrt b, sqrt(1-b))`, the two angles differ by at least
  `arccos(sqrt eps) - arcsin(sqrt eps) = pi/2 - 2 arcsin(sqrt eps)`,
  whose cosine is `2 sqrt(eps(1-eps))`. Set
  `Lambda(eps) = -ln(2 sqrt(eps(1-eps)))`; for `eps = 2^-u`,
  `Lambda = (1/2) ln(2^(2u-2)/(2^u-1))`.

## 2. The exact structure of the pair

### 2.1 The spectra and the matrix `R`

**Theorem 2.1 (proved here; finite parts checked exactly).** Let `S`, `T`
be the pair of Sec. 1.1. Then:

1. the `L`-spectra of `S` and `T` are multisets of `h = 1200` windows each
   and agree on exactly `1197` of them; three windows occur only in `S` and
   three only in `T`, each with multiplicity one;
2. the six differing windows are `(letter) v (letter)`:
   `S` has `C v G`, `T v C`, `A v A`; `T` has `T v A`, `C v C`, `A v G`;
3. `q_S - q_T = (1/h) R (x) P_v` with `P_v(z) = prod_i K(v_i, z_i)` and
   `R(x,y) = sum_{j} eps_j K(a_j,x) K(b_j,y)` over the six connector pairs
   `(a_j,b_j,eps_j)` of item 2 (sign `+1` for `S`'s windows, `-1` for
   `T`'s). The `4 x 4` matrix `R` has exactly six nonzero entries, all
   `+-196/225`:
   `R(A,A) = -R(A,G) = -R(T,A) = R(T,C) = 196/225` and
   `R(C,C) = -R(C,G) = -196/225` (all other entries are `0`);
   `||R||_1 = 392/75`, `max |R| = 196/225`, and `rank R = 2`;
4. `TV(q_S, q_T) = ||R||_1/(2h) = 49/22500`;
5. `max_y |q_S(y)-q_T(y)| = (1/h) max |R| (19/20)^{L-2}
   = 9.8830... x 10^-13`.

*Proof.* Item 1: every window starting at a non-connector position is
`v[i:] c v[:i]` with `i in [0,398)` and `c` one of the three connectors, and
each `(i,c)` occurs once (there are three `v`-blocks and each connector is
attached to one of them), so the `1194` non-connector windows form the same
multiset for `S` and `T`. Of the six windows starting at a connector
letter, the three starting at a first connector letter (`AC v`, `GT v`,
`CA v`) are common to `S` and `T`; the three starting at a second
connector letter are the differing windows of item 2, listed by direct
inspection. Hence the multiset intersection has `1194 + 3 = 1197` windows. Item 2: the window at a connector's second
letter is `(second letter) v (first letter of the next connector)`, and the
connector order is `AC, GT, CA` for `S` and `GT, AC, CA` for `T`. Item 3 is
the linearity of the mixture: the common windows cancel and each differing
window contributes `K(a,.) (x) P_v (x) K(b,.)`. The entries of `R` are
computed exactly in the verifier (Block A); `rank R = 2` follows from
`row_G = 0` and `row_T = -(row_A + row_C)` with `row_A`, `row_C`
independent. Item 4: `||(1/h) R (x) P_v||_1 = (1/h) ||R||_1 ||P_v||_1`
and `||P_v||_1 = 1`; `TV = ||.||_1/2`. Item 5: `max_z P_v(z) =
(19/20)^{L-2}` at `z = v`, and `max_{x,y} |R(x,y)| = 196/225`. All items
are checked exactly (Block A). `[]`

Remark 2.2. The pair is *not* hard for full-read statistics in the
strongest sense: `D_B <= -ln(1-49/22500) = 0.0021801...` and
`C >= D_B >= TV^2/2 = 2.3714... x 10^-6`. A sufficient bound for the
optimal two-point test at `u = 3`: the likelihood-ratio test has each
error at most the error sum, which is at most the affinity
`A^n = e^{-n D_B} <= e^{-n TV^2/2}`; so `880000` reads suffice (since
`880000 * TV^2/2 > 3 ln 2`, checked with rigorous brackets in the audit
checker). The minimax lower bound `X5(2)` at `B = h = 1200` is
`1200^4 3/(52500 * 400) = 2.96... x 10^5`. The pair separates the two
truths at a constant factor of the yardstick; it is adversarial for
*sub-read* statistics (which are exactly blind), not for full-read ones.
This is why the packet's pair gives a necessary condition but no
refutation.

## 3. A necessary condition for every branch

**Theorem 3.1 (proved here, repaired in audit).** Let
`q = (H_q, N_q, out_q)` be a promise-certified branch with constants
`C_0 >= 1`, `c_q`. Let `g in H_q`, `S in C_506` with `|S| <= B`, `S` not
a rotation of `g`, `u >= 3`, and let `n` be an integer with
`n >= N_q(B,L,u)` and `n >= C_0 N*(B,L,2^-u)`. Write
`eps = 2^-u` and `Lambda_u = -ln(2 sqrt(eps(1-eps)))`. Then

```
TV(q_S^{tensor n}, q_g^{tensor n}) >= 1 - 2^{1-u},
```

and consequently

```
n D_B(q_S, q_g) >= Lambda_u,      n TV(q_S, q_g) / (1 - TV(q_S, q_g)) >= Lambda_u.
```

*Proof.* Let `E` be the event that `out_q` returns a verified pair whose
word is a rotation of `g` (the branch and its verifier may be randomized
and adaptive; `E` is an event on the output law, and the argument below
only coarse-grains the read law to `E`). By `(P-complete)` at `g` and
`B`, `Pr_g[E] >= 1-eps`. Since `g` is not a rotation of `S`, a rotation
of `g` is not a rotation of `S`, so by `(P-sound)` at `S` and `B`,
`Pr_S[E] <= eps`. Hence
`TV >= Pr_g[E] - Pr_S[E] >= 1 - 2^{1-u}`. The affinity of the product
laws is `A^n = e^{-n D_B}`; coarse-graining to the binary event `E`
cannot decrease affinity (Sec. 1.4), and with `a = Pr_g[E] >= 1-eps`,
`b = Pr_S[E] <= eps` the binary affinity is at most
`2 sqrt(eps(1-eps))` (Sec. 1.4). Thus `e^{-n D_B} <= 2 sqrt(eps(1-eps))`,
i.e. `n D_B >= Lambda_u`. Finally
`D_B <= -ln(1-TV) <= TV/(1-TV)`, so
`n TV/(1-TV) >= n D_B >= Lambda_u`. `[]`

Remark (repair). An earlier version of this theorem claimed
`n D_B >= (u-1) ln 2` via the step "`TV <= 1-A^n`". That step is false:
in general `TV >= 1-A` (Sec. 1.4), e.g. `p=(1/2,1/2)`, `q=(1,0)` has
`TV=1/2 > 1-A = 1-sqrt(1/2)`. The corrected bound above is what the
argument proves; the originally claimed stronger form is withdrawn
(for arbitrary law pairs the stronger form is false: the Bernoulli pair
`(1-eps,eps)`, `(eps,1-eps)` at `n=1` has both errors `eps` under the
identity test and `D_B = Lambda_u < (u-1) ln 2`; see the audit note).

Remark. The theorem is about the interface, not about a statistic: it
holds for every branch, full-read or not. It is the general form of the
argument of [r2-open-506.md](r2-open-506.md) Proposition 4.2, which used
subadditivity `TV_n <= m TV` over `m` fully-read reads; the exponential
form `TV_n <= 1 - e^{-n D_B}` is sharper and needs no sub-read structure.

**Corollary 3.2 (the frontier at the pair; proved here, repaired in
audit).** For the pair of Sec. 2, `D_B <= -ln(1-TV) = 0.002180152...`, so
any branch that is complete on one of `S`, `T` and sound against the
other satisfies

```
n >= 190 (u = 3),    n >= 333 (u = 4),    n >= 485 (u = 5),
```

where `n` is any read count at which both clauses apply (e.g.
`n = max(N_q(B,L,u), C_0 N*(B,L,2^-u))`).

*Proof.* `n >= Lambda_u / D_B >= Lambda_u / (-ln(1-TV))`; with
`U = -ln(1-TV)` the brackets `189 U < Lambda_3 < 190 U`,
`332 U < Lambda_4 < 333 U`, `484 U < Lambda_5 < 485 U` are checked with
rigorous `ln` brackets in the companion verifier (Block A). `[]`

Comparison. [r2-open-506.md](r2-open-506.md) Proposition 4.2 gives
`m >= 345` (`u = 3`), `402` (`u = 4`), `431` (`u = 5`) *fully-read reads*
for `m`-full-read interfaces (the sub-read part being free). Corollary
3.2 counts *total* reads `n` for an arbitrary branch. The two numbers
are therefore not directly comparable (an `m`-full-read branch may use
`n >> m` total reads, and Corollary 3.2 does not bound `m`); numerically
the corrected general bound is smaller at `u = 3, 4` and larger at
`u = 5`.

**Corollary 3.3 (with the yardstick upper bound; proved here).** Under the
same hypotheses, with `B >= max(|g|, |S|)` and `(Upoly)`,

```
max(c_q, C_0) >= Lambda_u / (D_B(q_S,q_g) * 4 B^4 (B+u)).
```

*Proof.* Take `n = max(N_q(B,L,u), C_0 N*(B,L,2^-u))`. Then
`n <= max(c_q,C_0) N*(B,L,2^-u) <= max(c_q,C_0) 4B^4(B+u)` and
`n >= Lambda_u / D_B`. `[]`

At the pair (`B = 1200`, `u = 3`) the right side is at most
`Lambda_3 / (U * 4 * 1200^4 * 1203) < 2 x 10^-14`, so Corollary 3.3 gives
no numerical constraint there: `D_B` is far too small. It is useful only
for statistics with a much smaller effective `D_B` (Theorem 4.1).

## 4. The exact-multiplicity statistic

The most literal reading of "tests the exact `L`-mer multiplicity structure
of a candidate against the reads" is the following kind.

**Definition 4.1 (exact-window kind).** A verifier is of the exact-window
kind if its acceptance depends on `(g, Y_1..Y_n)` only through the vector
`(N_w)_{w in A_g}` of counts `N_w = #{i : Y_i = w}` of reads exactly equal to
a window of `g`, together with `h_g` (equivalently, together with the last
coordinate `n - sum_{w in A_g} N_w`).

Every test of the kind is a function of a multinomial vector over
`|A_g| + 1` categories, and the best possible one between two truths is the
likelihood-ratio test, whose per-read exponent is the Chernoff information
of the two multinomials. The following is exact about that information.

**Theorem 4.1 (proved here; exact finite computation).** At the pair
`S`, `T` (`L = 400`, `h = 1200`), let `p` and `p'` be the one-read laws of
the vector `(N_w)_{w in A_S}` under `S` and under `T`. Then

```
KL(p||p') = sum_w p_w ln(p_w/p'_w) + p_o ln(p_o/p'_o) in (7.30, 7.31) x 10^-12,
```

the "other" coordinate being `o = {A,C,G,T}^L \ A_S`. Since
`D_B(p,p') <= KL(p||p')/2` (Jensen: `A = E_p sqrt(p'/p) >=
e^{-KL/2}`), any exact-window test that separates `S` from `T` with both
errors `<= 2^-u` needs at least `2 Lambda_u / KL` reads (Theorem 3.1's
affinity argument applied to the statistic's laws; at `u = 3` this is
`>= 1.1 x 10^11` reads), while `880000` reads suffice for the optimal
unrestricted test (Remark 2.2): the exact-window kind is more than
`1.28 x 10^5` times suboptimal on the pair. A second instance of the same
construction at `L = 1000` (a fixed seed word) gives
`KL = 1.2587 x 10^-25` and hence at least `6.5 x 10^24` reads, against
`(Upoly) = 9.73 x 10^17` at `B = h = 3000`: `max(c_q,C_0) >= 6.7 x 10^6`.

*Proof.* The formula: for `w in A_S`, `p_w = (1/h)((19/20)^L + sum_{x != x_0}
K^{tensor L}(S_x, w))` with `x_0` the aligned start, and every other window
has Hamming distance at least `10` from `w`: the mismatch count of two
windows whose `v`-parts are shifted by `s != 0` is at least
`M_s - 4 >= 268`, where `M_s = #{t in Z_398 : v_t != v_{t+s}}` and
`min_{s!=0} M_s = 272` (checked exactly), and all other cases are computed
exactly. So the tail is at most `h (19/20)^{390}(1/60)^{10} < 5 x 10^-24`
against a leading term `(19/20)^L = 1.21 x 10^-9`. The bracket of the sum is
computed with fixed-point `ln` brackets; the necessary condition
`n D_B >= Lambda_u` together with `D_B <= KL/2` gives
`n >= 2 Lambda_u / KL`. The suboptimality factor against the sufficient
bound `880000` of Remark 2.2 exceeds `1.28 x 10^5`. All numbers are
bracketed exactly in the verifier (Block D; independently re-derived in
the audit checker, Blocks C-D, by close-pair enumeration with a
`57^-25` tail bound). `[]`

Remark 4.2 (the scaling in `L`). The dominant terms of the `KL` are the six
differing windows: for each, `p_w ~ (19/20)^L/(3L)` and the nearest window
of the other truth is at Hamming distance one, so `p'_w / p_w ~ (1/60)/(19/20)
= 1/57`, giving `KL ~ 2 ln(57) (19/20)^L / L` (the exact `KL` at `L = 400` is a
factor `~3.3` below this crude estimate). Hence the exact-window required
read count is estimated to grow like `(20/19)^L L`, and the ratio to
`(Upoly)`, `n_win/(4 h^4 (h+u))`, like `(20/19)^L / L^4`. The two exact
instances give a ratio of order `10^-5` at `L = 400` (no constraint) and
`>= 6.7 x 10^6` at `L = 1000`; extrapolating the `(20/19)^L` growth, the
ratio reaches `2^4149` at `L` of order `6 x 10^4` (an order-of-magnitude
estimate calibrated at the two exact instances, not verified at that `L`).

The second instance is what makes the failure non-vacuous: at `L = 1000`
the exact-window kind needs `max(c_q,C_0) >= 6.7 x 10^6`. Whether the
required constant grows without bound in `L` along this construction is
**not proved here**: it would require an upper bound on the per-read `KL`
for general `L` (with the requisite properties of the seed word `v` at
every `L`), whereas Remark 4.2's scaling is a heuristic estimate
calibrated at the two verified instances. What is proved is the bound at
`L = 1000` alone.

Remark 4.3 (why `L = 400` alone cannot refute the kind at the promise
scale). Theorem 4.1 gives `max(c_q,C_0)` of order `10^-5` at `L = 400` by
Corollary 3.3 -- no constraint. The reason is structural, not technical:
for a statistic with Chernoff information `C_stat`, a refutation needs
`C_stat N_ub * max(c_q,C_0) < Lambda_u`, and `N_ub` is a *five*-th power
of `B`, while the pair's `C_stat` is exponentially small only through
`(19/20)^L`. The gap is closed only at `L` where the exponential wins,
which is what Remark 4.2 estimates.

## 5. What a kind-refutation at the promise scale requires

**Proposition 5.1 (proved here; a logical reduction).** Let `K` be any kind
of verifier and fix an explicit pair `S`, `T` and a branch with verifier of
kind `K`, complete on `T` (say) with `N_q <= c_q N*` and sound against `S`.
Then:

```
some n with  C_0 N* <= n  and  n < n_K
```

where `n_K` is the smallest read count at which some test of kind `K` can
have error `<= 2^-u` against both laws of the pair. Consequently every
refutation at the promise scale proves `max(c_q, C_0) >= n_K / N_ub` for
some upper bound `N_ub >= N*` at `B = max(|S|,|T|)`, and no refutation
follows from a lower bound on `N*`.

*Proof.* `(P-complete)` and `(P-sound)` must both hold at
`n = max(N_q, C_0 N*)`; if that `n` is `< n_K`, the test cannot separate the
pair with the two error bounds, so one clause fails. For the last claim:
`n <= max(c_q,C_0) N* <= max(c_q,C_0) N_ub`. `[]`

This is why the pair can only give a *frontier* (Corollary 3.2) without an
`N*` upper bound. Two further consequences, both exact:

* **Histogram-ball kinds are not refutable beyond TV.** Let the kind be
  "accept only if `||hat p - q_g||_inf <= tau`" for some `tau` (the
  sup-norm kind). Completeness forces `tau >= tau(n)` with
  `tau(n)^2 = ((u+2) ln 2 + L ln 4)/(2n)` (the standard
  Hoeffding-plus-union-bound radius; not proved in this note -- the
  arithmetic below is checked, and no refutation is claimed from it). A test of the kind may accept on
  any *subset* of the ball, so the exact condition is again
  Theorem 3.1. The *full ball* with radius `tau(n)` has
  `n_K = 8((u+2) ln 2 + L ln 4)/Delta_inf^2 = 4.570... x 10^27` at the pair
  (`Delta_inf = 9.883 x 10^-13`), i.e. `n_K/N_ub = 4.58 x 10^11`, but a
  subset test escapes this bound; the kind is not refuted (Block E checks
  the arithmetic, and the note claims no refutation from it).
* **The exact-window kind scales as in Remark 4.2 (estimate)**: at
  `L = 1000` it forces `max(c_q,C_0) >= 6.7 x 10^6` against `(Upoly)`, at
  `L = 400` it forces only a constant of order `10^-5` (no constraint),
  and the extrapolated growth to `2^4149` at `L` of order `6 x 10^4` is an
  estimate, not a proof for general `L`.

**What is left for the positive direction.** The verifier must decide
between `q_g` and every `q_S`, `S in C_506`, `|S| <= B`, in `O(nL)`. The
optimal per-pair test is the likelihood ratio, which needs `q_g(y)` per
read; `q_g(y) = (1/h_g) sum_x prod_i K(g_{x+i}, y_i)` is a contraction of a
cyclic chain of `h_g` states against `y` and no `O(L)`-per-read algorithm is
known for it (the naive cost is `O(h_g L)` per read, the pruned trie is
useless because `q_g(y) <= (19/20)^L` for every `y`, so every window is
below any useful pruning threshold). This is the same support/testing step
as [r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 5.5, and it stays
open.

## 6. Finite verifier

`python3 docs/research/verify_506_r2_full.py` runs 101 exact checks in about
half a minute (standard library only; exact integers and `Fraction`s; `ln`
by fixed-point `atanh` brackets with directed rounding; square and `k`-th
roots by integer roots of scaled integers; no randomness):

* **Block A.** The pair at `L = 400`: `h = 3L`; `1197` common windows and
  three `+`/three `-` gaps of one; the six differing windows have middle `v`
  and the connector pairs of Theorem 2.1; `R` with `max |R| = 196/225`,
  `||R||_1 = 392/75`, `rank R = 2`; `TV = 49/22500`;
  `Delta_inf < 10^-12`; `-ln(1-TV) > TV`; and the corrected frontier
  brackets `189 U < Lambda_3 < 190 U`, `332 U < Lambda_4 < 333 U`,
  `484 U < Lambda_5 < 485 U` with `U = -ln(1-TV)`, i.e.
  `n >= 190/333/485`.
* **Block B.** `R2_open` membership: `dmin(S) = dmin(T) = 2 < 127`,
  primitive, every `(L-1)`-mer once, `6L <= 5h`, `h < K` (exact
  integers).
* **Block C.** A small instance (`L = 6`, `v = AGTC`, `h = 18`), all `4096`
  reads enumerated exactly: `TV = 98/675 = ||R||_1/(2h)`;
  `chi^2(q_S||q_T) = chi^2(q_T||q_S)` exactly; `KL` both ways ~ `0.4809`;
  `H^2 ~ 0.19706`; `D_B ~ 0.10373`; `TV >= 1 - e^{-D_B}` and
  `D_B <= -ln(1-TV)`; the Chernoff exponent on the grid `t = j/20` is
  maximized at `t = 1/2` with value `D_B`; the one-read likelihood-ratio
  error is `1 - TV`.
* **Block D.** The exact-window per-read `KL` at the pair (`L = 400`,
  bracketed in `(7.30, 7.31) x 10^-12`) and at a second instance
  `L = 1000` (a fixed seed word, `KL = 1.2587 x 10^-25`), with the
  membership checks (`h in R2`, primitive, `(L-1)`-mers unique,
  `dmin <= 2`) at both lengths, and the corrected constants
  `n_win >= 1.1 x 10^11` at `L = 400` (suboptimality `> 1.28 x 10^5`
  against the sufficient `880000`) and `max(c_q,C_0) >= 6.7 x 10^6` at
  `L = 1000` against `(Upoly) = 9.73 x 10^17`.
* **Block E.** The sup-norm ball arithmetic: `n_K > 10^27`,
  `n_K/N_ub > 4 x 10^11` at `L = 400`, monotone growth of the bracket in
  `L`, and `> 2^4149` at `L = 30000` (the scaling of the formula; the
  verified pair instance is `L = 400`).

## 7. What is proved, imported, finite, open

**Proved here.** Theorem 2.1 (pair structure, items 1-5); Theorem 3.1
(necessary condition, corrected form); Corollary 3.2 (frontier
`190/333/485`); Corollary 3.3; Theorem 4.1 (exact-window `KL` at
`L = 400` and `L = 1000`, and the corrected suboptimality factor);
Proposition 5.1 (the reduction); the discussion of the sup-norm ball.
Remark 4.2's `L`-scaling is an **estimate**, not proved here.

**Imported (audited scopes).** Definitions V/P and `X5(1)-(4)`
(composition3, audited); the pair and its `C_506 cap R2` membership
(r2-mass Theorem 4.2, audited); `S, T in R2_open` (r2-open Theorem 2.1);
`(Upoly)` (psound-wide Sec. 4.1, audited PASS with `R-W4`); the
`m`-full-read frontier (r2-open Prop. 4.2); per-read blindness (r2-mass-fp
Sec. 4.1, audited).

**Finite computations (evidence for the listed instances only).**
[`verify_506_r2_full.py`](verify_506_r2_full.py), 101 exact checks:
Theorem 2.1 items 1-5, the frontier brackets, `R2_open` membership,
the small-case identities, the exact-window `KL` brackets at `L = 400` and
`L = 1000`, the sup-norm arithmetic.

**Open.** A full-read certificate on `R2_open` with `(P-sound)` and
`(P-complete)`; a refutation of any full-read kind at the promise scale;
`(SUP')`; `(PSOUND)`; `X8'`; `O2`; milestone 2. Also open: the exact value
of the Chernoff information of the pair (bracketed at `t = 1/2` in the
small instance only) and whether `C_0` can be chosen uniform in `L`.

## Ledger

**Question.** A full-read `L`-mer multiplicity certificate for `R2_open`
(or a large subclass) with `(P-complete)`, `(P-sound)`, `O(nL)` work, `C`
uniform in `B` and `delta`, not knowing `h` or `B`; or a refutation of a
stated kind with an explicit pair.

**Result.** No certificate and no kind-refutation at the promise scale. A
necessary condition for every branch (corrected form), with the exact
frontier at the explicit pair: `n >= 190/333/485` at `u = 3/4/5` for
total reads (compare `345/402/431` fully-read reads for `m`-full-read
interfaces; different counts). The exact pair structure: `1197` common
windows, six differing `(letter) v (letter)` windows, `rank R = 2`,
`max |R| = 196/225`, `TV = 49/22500`,
`max_y |q_S-q_T| = 9.883 x 10^-13`. The exact-window multiplicity
statistic has per-read `KL` in `(7.30, 7.31) x 10^-12`, is provably more
than `1.28 x 10^5` times suboptimal on the pair (against the sufficient
`880000` bound), and at `L = 1000` needs `max(c_q,C_0) >= 6.7 x 10^6`;
growth in `L` like `(20/19)^L` is an estimate, not proved. A refutation
of any kind at the promise scale is shown to be exactly a statement
about an upper bound on `N*` at `B > L`; the known bound `(Upoly)` does
not suffice at `L = 400`.

**Epistemic class.** Proved here: the necessary condition, the pair
structure, the exact-window suboptimality, the reduction. Imported audited:
the pair, `(Upoly)`, `X5`, Definitions V/P. Finite exact computations:
the verifier. Numerical estimates (the `L`-scaling of the crossing points)
are labelled and not verified. No lower bound for general `O(nL)`
algorithms, no certificate, no milestone completion.

**Assumptions.** Exactly `epsilon = 1/20` symmetric substitution; the
scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
Definitions V and P of composition3 Sec. 3.2; `L >= 400` for the `R2_open`
statements; `(Upoly)` at its audited scope for Corollary 3.3 and Sec. 5.

**Evidence.** [verify_506_r2_full.py](verify_506_r2_full.py), 101 exact
checks; the proofs of Secs. 2-5; the audited imports of Sec. 1.3; the
independent audit checker
[verify_506_r2_full_audit.py](verify_506_r2_full_audit.py).

**Failed approaches.** (i) Refuting sup-norm histogram balls at the promise
scale: blocked because the acceptance region may be any subset of the ball
(Sec. 5). (ii) Refuting the exact-window kind at `L = 400`: the required
constant is of order `10^-5` (Remark 4.3); at `L = 1000` the forced
constant exceeds `6.7 x 10^6`, and growth in `L` is estimated but not
proved. (iii) Proving
`(P-sound)` from an `N*` upper bound: an upper bound *lowers* the soundness
threshold and makes `(P-sound)` harder, not easier (only lower bounds on
`N*` help a proof). (iv) Evaluating `q_g(y)` per read in `O(L)` (the
likelihood-ratio route): no algorithm known; pruning is useless because
`q_g(y) <= (19/20)^L`.

**Recommended next packet.** Either (a) a different explicit pair with a
much smaller Chernoff information (so that the frontier `Lambda_u/D_B`
exceeds `(Upoly)` at `B = h` and the exact-window kind is refuted at
`L = 400`), or (b) a support-recovery attack on `(SUP')` with the Eulerian
constraint, or (c) a tag with `O(nL)` simultaneous separation (the
`(PSOUND)` direction), tested first on the pair here.

**Branch and commit.** `research/506-s50-r2full-20261215`, based on
`origin/research/506-s50-r2open-20261215` with `origin/optimal-noisy`
merged in.
