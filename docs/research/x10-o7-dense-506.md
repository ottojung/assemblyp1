# X10 O7 dense: a memory-efficient exact moment computation, and the Berry-Esseen/Chernoff certificate in the dense regime at the two-run pair

Status: **research note; independently audited with repairs R-O7D-1--R-O7D-5
(2026-12-19), see [x10-o7-dense-506-review.md](x10-o7-dense-506-review.md).**
Session 50, 2026-12-19, branch `research/506-s50-o7dense-20261219`, based on
`origin/optimal-noisy` (`b18b952c`). Exactly `epsilon = 1/20`; no Lean. It attacks the two-run
pair in the **dense regime** left unreached by
[x10-o7-be-506.md](x10-o7-be-506.md) §6: the exact moment computation that
the certificate needs was killed by memory pressure there (be §6 and its
ledger, recorded as a failed approach). Here the moments are recomputed
exactly by a recurrence scheme that keeps `O(L)` bits instead of the full
pmf, the certificate of [x10-o7-be-506.md](x10-o7-be-506.md) (repaired
R-O7BE-1) is run at seven values of `L` in `[40000,46000]`, and it **fails
at every window type there**. It does not decide `(M1)`, `(M0)` or
`(6.1)` at any `L`, does not prove Lemma W, and does not close O7 (O7 stays
**OPEN**, E27 keeps its label); it claims no milestone completion.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

Read first on `origin/optimal-noisy`, in repaired form: the scope lock;
the O7 and E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-be-506.md](x10-o7-be-506.md) with
[x10-o7-be-506-review.md](x10-o7-be-506-review.md) (R-O7BE-1--4);
[x10-o7-qpair-506.md](x10-o7-qpair-506.md) with
[x10-o7-qpair-506-review.md](x10-o7-qpair-506-review.md) (R-O7PQ-1--5);
[x10-o7-mw-506.md](x10-o7-mw-506.md) with
[x10-o7-mw-506-review.md](x10-o7-mw-506-review.md) (R-O7MW-1--6);
[x10-o7-m0-506.md](x10-o7-m0-506.md) with
[x10-o7-m0-506-review.md](x10-o7-m0-506-review.md) (R-O7M0-1--8);
[x10-o7-tq-506.md](x10-o7-tq-506.md) with
[x10-o7-tq-506-review.md](x10-o7-tq-506-review.md) (R-O7TQ-4--8);
[x10-o7-quant-506.md](x10-o7-quant-506.md) with
[x10-o7-quant-506-review.md](x10-o7-quant-506-review.md) (R-O7Q-1--7);
[x10-o7-w-506.md](x10-o7-w-506.md) with
[x10-o7-w-506-review.md](x10-o7-w-506-review.md) and
[x10-o7-wfix-506-review.md](x10-o7-wfix-506-review.md) (R-O7W-1--7,
R-O7WF-1--3); [x10-o7-sparse-506.md](x10-o7-sparse-506.md) with
[x10-o7-sparse-506-review.md](x10-o7-sparse-506-review.md) (R-O7SP-1--10);
[x10-o7-anti7-506.md](x10-o7-anti7-506.md) with
[x10-o7-anti7-506-review.md](x10-o7-anti7-506-review.md) (R-O7A7-1--14);
and [lemmaw-llt-506.md](lemmaw-llt-506.md),
[lemmaw-saddle-506.md](lemmaw-saddle-506.md),
[lemmaw-multi-506.md](lemmaw-multi-506.md),
[lemmaw-near-506.md](lemmaw-near-506.md) with their reviews.

Companion finite verifier:
[`verify_506_x10_o7_dense.py`](verify_506_x10_o7_dense.py) (standard
library only; integers and `Fraction`s only; no randomness; no floating
point in any decision; no substring tests; own code, no code shared with
any other 506 verifier). It prints `OK (1260 exact checks)` in about 1m53s
at 39.6 MB peak RSS, and `OK (1941 exact checks)` with `--long` in about
3m28s; both were run under `ulimit -v 1500000` (1.5 GB).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **imported standard** (textbook fact in
explicit form), **verified finite** (exact bounded computation; listed
instances only), **computed exact**, **computed float (evidence only)**,
**conjectured**, **open**, **refuted**.

## 0. Result

Setting as in [x10-o7-qpair-506.md](x10-o7-qpair-506.md) §1 (imported
audited): the two-run pair `S_L = A^{L+5}C` (`h = L+6`) and
`g_L = A^{L+12} C A^{L-2} C` (`m = 2L+12 = 2h`), the channel
`K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `K_L = floor(L/25)`,
`eta_L = (59/56)^L 59^{-(K_L+1)}`, `B_L = 2L+12`,
`n_L = 4 C0 B_L^4 (B_L+3)` (`C0 = 1` here),
`P_d(k) = [z^k] (19+z)^{L-d}(1+59z)^d/(20^{L-d}60^d)`,
`k(Y,w) = #{i : Y_i != w_i}`,
`F_w(Y) = (59/56)^L (-1/59)^{k(Y,w)} 1[k(Y,w) > K_L]`,
`A(w) = (1/n) sum_i F_w(Y_i)`, `phi_x(w) = E_x[F_w]`,
`sigma_x^2(w) = Var_x(F_w)`, `u_g(w,b) = max{ell : Pr_g[A(w) >= ell] >= b}`.
The certificate is the one of [x10-o7-be-506.md](x10-o7-be-506.md)
(repaired R-O7BE-1), restated as Theorem D-CERT in §1.

**Theorem D1 (memory-efficient exact moments; proved here).** *For
`0 <= d <= L` and `K >= 0` let `c_k = [z^k] (19+z)^{L-d}(1+59z)^d`. Then*

```
c_0 = 19^(L-d),   c_{-1} = 0,
c_{k+1} = [ (L-d + 1121 d - 1122 k) c_k + 59 (L-d+d-k+1) c_{k-1} ] / (19(k+1)),
```

*the division being exact, and hence, with `S1_K = sum_{k<=K} (-1)^k 59^{K-k} c_k`
and `S2_K = sum_{k<=K} 59^{2(K-k)} c_k` accumulated on the fly,*

```
sum_{k<=K} (-1/59)^k P_d(k) = S1_K / (59^K 20^(L-d) 60^d),
sum_{k<=K} 59^(-2k)   P_d(k) = S2_K / (59^(2K) 20^(L-d) 60^d).
```

*Only `c_{k-1}, c_k, S1, S2` are stored: `O(L)` bits, against `O(L^2)` for
the full pmf (`L+1` rationals of `O(L)` bits each). The tail `k > K` is not
truncated: it is the exact closed form of [x10-o7-mw-506.md](x10-o7-mw-506.md)
Lemma 4.1 (imported audited, R-O7MW-4), so no truncation error is incurred
(Theorem D2).* Verified finite: every `c_k` for `k <= K_L`, `d <= 3`,
`L = 2..40` equals the direct binomial formula, and the resulting `G_d`,
`G2_d` equal the full-pmf sums for `L = 2..60` (verifier [A], [B]).

**Theorem D2 (no truncation error; proved here from imported audited
inputs).** *With `alpha = (59/56)^L`,*

```
G_d  = alpha   ( E_full[(-1/59)^k] - S1_K / (59^K 20^(L-d) 60^d) ),
G2_d = alpha^2 ( E_full[59^(-2k)]  - S2_K / (59^(2K) 20^(L-d) 60^d) ),
E_full[(-1/59)^k] = (56/59)^L if d = 0 else 0,  E_full[59^(-2k)] = (3307/3481)^(L-d) (1/59)^d.
```

*Proof.* mw Lemma 4.2 (imported audited, R-O7MW-4) writes `G_d` and `G2_d`
as the untruncated expectation minus the sum over `k <= K`; Lemma 4.1
gives the untruncated values, and Theorem D1 gives the truncated sums. The
closed forms are checked exactly: `3307/3481 = 19/20 + 1/(20·59^2)` and
`1/59 = 1/60 + (59/60)/59^2` (verifier [A]). []

**Theorem D3 (integer certificate; proved here).** *Every quantity that
the certificate of Theorem D-CERT decides, and the two displayed pins of
§3, are exact comparisons of integers: with the unreduced forms
`var_g = vgn/vgd`, `var_S = vsn/vsd`, `mu_g - mu_S = X/(m h Q)`,
`f = eta_L = fn/fd` (`fn = 59^{L-K-1}`, `fd = 56^L`) and
`sqn = isqrt(n) <= sqrt(n)`,*

```
d > 0 (bracket)  <=  X > 0 and X sqn gu_d z_den > z_num gu_n m h Q,
d > 0 (exact)    <=  X > 0 and X^2 sqn^2 z_den^2 vgd > z_num^2 vgn (m h Q)^2,
eps > margin     =>  eps_n margin_den > margin_num eps_d,
eps' > margin    <=>  4 fn^2 margin_den^2 vgd > margin_num^2 vgn sqn^2 fd^2,
floor(10^6 shift) = (sqn X su_d 10^6) // (m h Q su_n),
floor(10^6 eps)   = (eps_n 10^6) // eps_d,   eps_n = 2 fn gl_d,  eps_d = fd gl_n sqn,
```

*where `gl_n/gl_d` and `gu_n/gu_d` are the `isqrt` lower and upper brackets
of `sqrt(var_g)`, `su_n/su_d` of `sqrt(var_S)`, `margin = Phi_lower(6/5) - 7/8`,
`eps` is the certificate's error term `2 f/(sqrt_lower(var_g) sqn)` and
`eps'` the same with the exact `sqrt(var_g)` (both use `sqn`). The first two forms are
sufficient for `d > 0` (the exact one is exact in `Var_g` only: it still
uses `sqn`); the `eps` forms compare an upper bound of `eps` with `margin`,
so `eps > margin` implies them, not conversely (R-O7D-1). The two `d`
forms and the two `eps` forms are each decided independently; at the seven
dense `L` below they agree at every window (verifier [E]).* Verified
finite: the integer route equals the `Fraction` certificate (floors and
decisions) at `L = 600, 1000`, every window (verifier [H]).

**The dense run (computed exact; verified finite).** At
`n = n_L`, `z = 6/5`, for each of the seven `L` below, **every** window
type `w1, B, w0, A^L` has `d <= 0` (in both the bracket and the exact-sqrt
form) and `eps = 2 eta_L/(sqrt_lower(Var_g) isqrt(n_L)) >
margin = Phi_lower(6/5) - 7/8 = 390141/43925000 = 0.008882...` (also with
the exact `sqrt(Var_g)`); hence the certificate of Theorem D-CERT fails at
every window type at these `L`. The displayed verifier forms are
one-sided (R-O7D-1); the failure itself is checked in both directions, with
`isqrt(n_L)+1` for `sqrt(n_L)` and `sqrt_upper(Var_g)` for `eps`, in the
audit verifier [verify_506_x10_o7_dense_audit.py](verify_506_x10_o7_dense_audit.py),
which also checks the exact `n`-based comparisons.
Table 1 gives the floors `floor(10^6 shift)` and `floor(10^6 eps)`
(`shift = sqrt(n)(mu_g-mu_S)/sqrt(Var_S)`, brackets at 64 decimal digits;
the full exact rationals are recomputed and compared in the verifier, and
the audit verifier checks that the lower and upper brackets give the same
floor, so the pins are the exact floors, R-O7D-2):

```
TABLE-BEGIN
L      window  floor(10^6 shift)  floor(10^6 eps)  d        eps>margin
40000  w1      -32               37058            <= 0     yes
40000  B       -44               41352            <= 0     yes
40000  w0       38               37058            <= 0     yes
40000  AL      -35               33219            <= 0     yes
41000  w1      -19               61577            <= 0     yes
41000  B       -26               68712            <= 0     yes
41000  w0       22               61577            <= 0     yes
41000  AL      -21               55198            <= 0     yes
42000  w1      -11              102456            <= 0     yes
42000  B       -15              114328            <= 0     yes
42000  w0       13              102456            <= 0     yes
42000  AL      -13               91843            <= 0     yes
43000  w1       -7              170691            <= 0     yes
43000  B        -9              190468            <= 0     yes
43000  w0        7              170691            <= 0     yes
43000  AL       -8              153009            <= 0     yes
44000  w1       -4              284716            <= 0     yes
44000  B        -6              317702            <= 0     yes
44000  w0        4              284716            <= 0     yes
44000  AL       -5              255222            <= 0     yes
45000  w1       -3              475464            <= 0     yes
45000  B        -4              530546            <= 0     yes
45000  w0        2              475464            <= 0     yes
45000  AL       -3              426209            <= 0     yes
46000  w1       -2              794886            <= 0     yes
46000  B        -2              886969            <= 0     yes
46000  w0        1              794887            <= 0     yes
46000  AL       -2              712541            <= 0     yes
TABLE-END
```

So: **certified by the certificate: none of the seven dense `L`** (the
certificate succeeds at every `L in [4,600]` except `465`, at
`[601,640]` and at `L = 5000`, imported audited from be and reproduced
here at `[4,600]` and `5000`). **Not certified: the seven `L` of Table 1**
- and the other `5994` values of `[40000,46000]` are simply **not
computed** here; no claim is made about them. **What that implies for
`(MW)`/`(6.1)`: nothing negative.** A failed certificate proves nothing
about `(MW)`, `(M1)` or `(6.1)`; it only removes this route at these `L`.
At the same seven `L` the m0 certificate of Theorem M0-6 ([x10-o7-m0-506.md](x10-o7-m0-506.md),
repaired R-O7M0-4; imported audited as an exact computation) **does**
hold (recomputed here, verifier [F]), so `(M1)` is true there and the pair
form question at these `L` is exactly whether `(M1) => (M0)` holds at the
pair - undecided (R-O7TQ-1--R-O7TQ-8). `(6.1)` at `[40000,46000]` stays
**OPEN**; `(M0)` stays **open** there.

**What remains.** Whether any window at any `L in [40000,46000]` can
certify: at the seven checked `L` none does, with `d <= 0` and `eps` at
least `3.7` times the margin at `40000` and `80` times at `46000`; a
uniform-in-`L` statement over the whole interval would need exact bounds on
`d` and `eps` in closed form, not a sweep. The `(MW)` hypothesis itself
(`Pr_S[A >= u_g(7/8)] <= 1/8`) is not computed here.

## 1. Setting and imports

The pair, `P_d`, `p_x(w)`, `k(Y,w)`, `T_w`, `F_w`, `A(w)`, `phi_x`,
`(M0)`, `(M1)`, `Psi_Z` and `(MW)` are as in
[x10-o7-qpair-506.md](x10-o7-qpair-506.md) §1 (imported audited,
R-O7PQ-1--5), and the certificate is Theorem CERT of
[x10-o7-be-506.md](x10-o7-be-506.md) as repaired by R-O7BE-1:

**Theorem D-CERT (imported audited, be Theorem CERT + R-O7BE-1).** *Fix
`L >= 2`, `n >= 1`, a window `w`, `z = 6/5`, `d = mu_g(w) - z sigma_g(w)/sqrt n
- mu_S(w)`, `f = eta_L`, `e_2 = E_S[F_w^2]`, `y = d f/(e_2 + d f)` and
`E = n d^2 (1-y)/(2 e_2)`. If `d > 0`, `y < 1`, `E >= 21/10` and
`Phi(6/5) - rho_g/(sigma_g^3 sqrt n) >= 7/8` (checked conservatively as
`Phi_lower(6/5) - 2f/(sigma_g sqrt n) >= 7/8`), then
`Pr_S[A(w) >= u_g(w,7/8)] <= 1/8`. Consequently `(MW)` holds at `(L,n)`
whenever some window `w` certifies, and by qpair Theorem 3.4 (R-O7PQ-2)
the pair form holds there.*

Imported audited inputs, at their scopes:

- The per-read moments `G_d`, `G2_d` and the closed forms
  (mw Lemmas 4.1--4.2, R-O7MW-4).
- The window profiles at the pair (anti7 Lemma 2.1, R-O7A7-1: `w_1` and
  `A^L` have `d <= 3`, `w_0` `d <= 2`, `B` `d <= 3`), used through the
  exact profile tuples `(13,2L-2,1)/(6,L)`, `(1,14,2L-3)/(1,6,L-1)`,
  `(2,13,2L-4,1)/(1,6,L-1)`, `(1,2,13,2L-4)/(0,2,6,L-2)`.
- Theorem M0-6 (m0, repaired R-O7M0-1/R-O7M0-4): `(M1)` holds at
  `w = A^L`, `n = n_L`, for every `L in [40000,46000]`.
- The exact `(6.1)` range `[4,464] u [466,600]` and the failure at `465`
  (anti2/anti3/anti6).
- The be sweep `[4,600]` with exception `465`, `[601,640]` and `5000`.

Imported standard: the `isqrt` brackets
`isqrt(pq 10^{2b})/(q 10^b) <= sqrt(p/q) <= (isqrt(pq 10^{2b})+1)/(q 10^b)`,
and `Phi_lower` (be Lemma Phi-lower).

## 2. The memory-efficient exact scheme

**Proof of Theorem D1.** Put `P(z) = (19+z)^a (1+59z)^b`, `a = L-d`,
`b = d`. Logarithmic differentiation gives

```
P'(z)/P(z) = a/(19+z) + 59 b/(1+59z),
P'(z)(19+z)(1+59z) = P(z)[ a(1+59z) + 59 b(19+z) ].
```

Comparing coefficients of `z^k`: with `P = sum c_k z^k`, the left side is
`sum_k [(19)(1) c_{k+1} + (1122 k) c_k + 59(k-1) c_{k-1}] z^k` (the
coefficient of `z^k` in `z·z^0` products: `19 c_{k+1}` from
`z^0·(19+z)(1+59z)`'s constant `19`, `1122 k c_k` from the linear part
`1122 z`, and `59 (k-1) c_{k-1}` from the quadratic `59 z^2`), and the
right side is `sum_k [(a + 59 b) c_k + 59(a+b) c_{k-1}] z^k`. Hence

```
19 c_{k+1} = (a + 1121b - 1122k) c_k + 59(a + b - k + 1) c_{k-1},
```

which is the displayed recurrence: the right side used `19 c_{k+1} +
1122 k c_k + 59(k-1) c_{k-1} = (a + 1121 b) c_k + 59(a+b) c_{k-1}` (the
coefficient `1121 = 19·59` comes from `59 b · 19`). Every coefficient is
an integer, so each `c_{k+1}` computed by the recurrence is the integer
coefficient; the verifier asserts exact divisibility at every step (an
inexact step raises). The forms for `S1_K`, `S2_K` follow by induction on
`K`: multiplying by `59` (resp. `3481`) shifts the weights and adds the new
term `(-1)^K c_K` (resp. `c_K`). []

**Cost (proved here, counting).** One `L` costs `4` coefficient streams of
`K_L + 1` terms each, each term `O(1)` multiplications of integers of
`O(L)` bits: `O(L K_L) = O(L^2)` bit operations, `O(L)` bits of memory. The
verified runs keep under 1.5 GB trivially: the default run peaks at 39.6 MB
measured RSS.

## 3. The dense run

**Theorem D4 (the dense run; computed exact, verified finite).** *At
`n = n_L`, `z = 6/5`, for every `L in {40000, 41000, 42000, 43000, 44000,
45000, 46000}` and every window type `w in {w_1, B, w_0, A^L}`:*

```
d(w) <= 0    (both with the exact sqrt and with the sqrt_upper bracket),
eps(w) = 2 eta_L/(sqrt(var_g) isqrt(n_L))  >  Phi_lower(6/5) - 7/8 = 0.008882...
```

*so the certificate of Theorem D-CERT fails at every window type at these
`L`. The exact floors are Table 1; the verifier recomputes the full
rationals.*

*Proof.* Exact integer arithmetic (Theorem D3) at each `L`: the verifier
checks `d > 0` false in both forms and `eps > margin` in both the `isqrt`
and the direct form; the pins of Table 1 are exact floor divisions. []

**Remark 3.1 (why it fails; computed exact).** Two independent causes
show up in Table 1. (i) The mean gap is tiny: `|shift| <= 44/10^6` at
`L = 40000` and `<= 2/10^6` at `L = 46000` (the shift is the mean gap in
`S` standard deviations; `w_0` has a positive shift at all seven `L`,
`B` a negative one), so `d <= 0` because `z sigma_g/sqrt(n_L)` exceeds the
gap. (ii) The Berry-Esseen error is large: `eps >= 0.0332` at `L = 40000`
and `>= 0.7125` at `L = 46000` (R-O7D-5: the smallest floor is `712541`,
so `0.7126` was too high), while `margin = 0.008882...`; `eps`
increases along the checked values (37058 -> 794887 in the `10^6`-floor
units at `w_0`). This is consistent with the non-uniformity of
[x10-o7-anti7-506.md](x10-o7-anti7-506.md) Theorem 2 (imported audited, and
about a different four-coordinate bound at `L >= 80000`, not this
one-coordinate certificate).

For contrast, at `L = 5000` the verifier reproduces the be pins
`shift >= 47261/50`, `E >= 445558`, `eps <= 109/10^10` at `w_0` (the
certificate succeeds), and over `[4,600]` exactly `L = 465` fails.

## 4. Relation to `(MW)`, `(M1)`, `(M0)`, `(6.1)` and O7

- **`(MW)`.** Not decided at any dense `L` by this note: the certificate
  fails at the seven checked `L`, so the proof of `(MW)` does not extend
  there (Corollary SWEEP of be holds elsewhere). `(MW)` is not refuted
  either - a failed certificate is not a failure of its conclusion.
- **`(M1)`.** It holds on `[40000,46000]` (m0 Theorem M0-6, imported
  audited as an exact computation; independently recomputed here at the
  seven `L`). Its consequence `(M0)` is not established (Theorem Q's pair
  form is open, R-O7TQ-1--8).
- **`(M0)`/`(6.1)`.** Neither is decided here. `(6.1)` at
  `[40000,46000]` stays **OPEN**; the exact range
  `[4,464] u [466,600]` and the failure at `465` are untouched.
- **O7.** Unchanged, **OPEN** (the universal statement is not proved);
  E27 keeps its label.
- **Milestone 2.** Not complete, and not claimed.

## 5. What remains

1. A uniform-in-`L` bound over `[40000,46000]` (or any subinterval) for
   `d` and `eps`: at the seven checked `L` the margin is missed by factors
   `>= 3.7` (`eps` at `40000`) and grows to `>= 80` at `46000`, so a
   pointwise certificate needs a fundamentally sharper error term, not a
   finer bracket.
2. The `(MW)` hypothesis itself (`Pr_S[A >= u_g(w,7/8)] <= 1/8`) at a dense
   `L`, which is a different object from the certificate (be's route only
   proves it through the certificate).
3. The pair form `(M1) => (M0)`, which is open and would settle `(6.1)`
   negatively at `[40000,46000]` if proved (since `(M1)` holds there).

## 6. Finite verifier

`python3 docs/research/verify_506_x10_o7_dense.py` prints
`OK (1260 exact checks)` in about 1m53s at 39.6 MB; `--long` prints
`OK (1941 exact checks)` in about 3m28s. Blocks:

- [A] the recurrence against the direct binomial formula, every
  `k <= K_L`, `d <= min(3,L)`, `L = 2..40`; the normalisation and exact
  mean of `P_d`; `A2 = 3307/3481`, `B2 = 1/59`;
- [B] `G_d`, `G2_d` from the scheme against the full-pmf sums,
  `L = 2..60`, every `d <= 3`;
- [C] the sweep `L = 4..600`: exactly `465` uncertified, and Table 1 of the
  be note reproduced exactly (window and the three pins, each an exact
  rational comparison);
- [D] the `L = 5000` pins at `w_0`;
- [E] the dense run at the checked `L` (default `40000, 42000, 44000,
  46000`; `--long` all seven): exact `d <= 0` and `eps > margin`, the
  integer routes agree with each other, and the pins of Table 1 are exact
  floor divisions;
- [F] the m0 certificate at the checked dense `L`, and
  `P_d(K+1)/P_0(K+1) = R_d/3^d` for `d = 0, 1, 2` against the audited
  closed form (m0 Lemma M0-5), an independent check of the recurrence at
  `k = K+1`;
- [G] real mutations, each killed by a named check: the recurrence
  coefficient `1121 -> 1120`; the truncation `K -> K-1` (changes `G2_1` at
  `L = 40`); `z = 3/2` instead of `6/5` (changes an exact `d` decision at
  `L = 465`; R-O7D-4: the text said `z = 1`, which was the earlier code);
  a margin of `1/10` instead of `Phi_lower(6/5)-7/8` (flips the
  `eps` decision at `L = 40000`, `A^L`); the atom-ratio denominator
  `60 -> 20`; `Q2` scaled by `59`;
- [H] the integer route equals the `Fraction` certificate (floors and
  decisions) at `L = 600, 1000`, every window;
- [C-long] (`--long` only) the sweep again, enumerating every certified
  window at every `L` (the same `Fraction` route; R-O7D-3: it is not an
  independent second route).

The all-`L` statements are Theorems D1--D3 and the imported Theorem
D-CERT; the dense run is a finite computation at the listed `L`.

## 7. Audit repairs (R-O7D-1--R-O7D-5, 2026-12-19)

Applied by the independent audit
[x10-o7-dense-506-review.md](x10-o7-dense-506-review.md) (audit verifier
[verify_506_x10_o7_dense_audit.py](verify_506_x10_o7_dense_audit.py), no
shared code). The recurrence, the no-truncation identity, the dense pins and
the sweep were independently reproduced.

- **R-O7D-1 (2026-12-19).** The integer forms of Theorem D3 and the dense
  run are one-sided: both `d` forms and both `eps` forms use
  `sqn = isqrt(n) <= sqrt(n)`, and the `eps` forms use `sqrt_lower(Var_g)`.
  Hence the displayed `d` forms are sufficient for `d > 0` (the "exact" one
  is exact in `Var_g` only), and the displayed `eps` forms bound `eps` from
  above, so `eps > margin` implies them, not conversely; the "`<=>`" and
  the claim that `d <= 0` / `eps > margin` follow as displayed were too
  strong. The assertions themselves are true: the audit verifier checks
  `isqrt(n)+1` for `sqrt(n)`, `sqrt_lower(Var_g)` for the `d` upper bound
  and `sqrt_upper(Var_g)` for the `eps` lower bound (and the exact
  `n`-based comparisons), and all seven dense `L` have `d <= 0` and
  `eps > margin` at every window type.
- **R-O7D-2 (2026-12-19).** Table 1's floors are floors of the 64-digit
  brackets, not a priori of the true `shift`/`eps`; the audit verifier
  checks that the lower and upper brackets give the same floor at every
  pinned window, so they are the exact floors. The verifier's `DENSE` pins
  are generated by its own `--emit-dense`, not parsed from this note; the
  audit verifier parses this note's table.
- **R-O7D-3 (2026-12-19).** §6 [C-long] is the same `Fraction` route with
  every certified window enumerated, not "a second route".
- **R-O7D-4 (2026-12-19).** §6 [G]'s `z = 1` mutation is `z = 3/2` in the
  final verifier.
- **R-O7D-5 (2026-12-19).** Remark 3.1's `eps >= 0.7126` at `L = 46000` is
  corrected to `>= 0.7125`: the smallest floor at `46000` is `712541`
  (`A^L`).

## Ledger

**Question.** In the dense regime `[40000,46000]` of the two-run pair,
where the exact moment computation was previously killed by memory
pressure, can the Berry-Esseen/Chernoff certificate of
[x10-o7-be-506.md](x10-o7-be-506.md) be run, and does it certify `(MW)`
there?

**Result.** The certificate is now runnable: the exact per-read moments are
computed by the three-term recurrence of Theorem D1 in `O(L)` bits with no
truncation error (Theorem D2), and every certificate quantity is decided by
integer comparisons (Theorem D3). At the seven `L` `40000, 41000, ...,
46000` the certificate **fails at every window type** (`d <= 0` and
`eps > margin`; Theorem D4, Table 1). So no new `(MW)` instance is proved in
the dense regime, and `(6.1)`/`(M0)` there stay **OPEN**; `(M1)` holds there
(m0 Theorem M0-6, recomputed) and the pair form is what remains.

**Epistemic class.** Proved here: Theorems D1--D3 (D2 from imported audited
mw Lemma 4.1--4.2; D3 from the `isqrt` brackets and be Lemma Phi-lower).
Imported audited: the pair setting and profiles (qpair, anti7), the
certificate Theorem D-CERT (be, R-O7BE-1), Theorem M0-6 (m0, R-O7M0-4) and
the `R_d` closed form (m0 Lemma M0-5), the exact `(6.1)` range and the
failure at `465`, the `[601,640]`/`5000` certificates of be. Computed exact
(verified finite): the dense Table 1 at the seven `L`; the `[4,600]` sweep
and the `L = 5000` pins reproduced. Open: whether any dense `L` can be
certified, `(MW)`, the pair form, `(M0)`, `(6.1)` for `L >= 601`,
`(H-cov)`, Lemma W in general, O7.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the two-run pair `S_L = A^{L+5}C`,
`g_L = A^{L+12} C A^{L-2} C`; `n = n_L` with `C0 = 1`; `z = 6/5`; 64-digit
`isqrt` brackets; the audited imports at their scopes.

**Evidence.** Sections 2--3; [verify_506_x10_o7_dense.py](verify_506_x10_o7_dense.py),
`OK (1260 exact checks)` (default) and `OK (1941 exact checks)` (`--long`),
39.6 MB peak RSS, under `ulimit -v 1500000`.

**Failed approaches.** The previous exact moment computation at `L = 40000`
(full pmf, `P_d` cache or lean single-length process) was killed by memory
pressure in the be packet; it is not retried as stated - this note replaces
it by the recurrence scheme. The certificate itself is now recorded as
failing at the seven checked dense `L`; retrying it there with the same
window family is pointless. The Gaussian four-coordinate comparison in the
dense regime is already recorded as non-uniform (anti7 Theorem 2).

**Recommended next packet.** Attack the pair form directly at `[40000,46000]`,
where `(M1)` is proved: either prove `(M1) => (M0)` from pair structure
(the maximal-witness route needs `(MW)`'s conclusion, which the certificate
does not give there), or find an exact anti-concentration input at one of
these `L` to refute it. Alternatively sharpen `eps` (a better explicit
Berry-Esseen constant or a direct anti-concentration bound for the lattice
law) to see whether any window in the sparse part of the interval can
certify.

**Branch and commit.** `research/506-s50-o7dense-20261219`, based on
`origin/optimal-noisy` (`b18b952c`); commits recorded in the final packet
ledger.
