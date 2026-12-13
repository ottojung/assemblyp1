# Independent re-audit of the repaired `L < h < 2L` length-guard note guard3 (#506 milestone 2)

Status: **independent re-audit, not the author's note.** Session 49, 2026-12-12,
branch `research/506-s49-g3reaudit-20261212`, based on the newest
`origin/optimal-noisy` at `2943c0b7` (pulled first). Audited objects, read out
of the object store and not edited: the original note
`docs/research/full-read-bl-guard3-506.md` and
`docs/research/verify_506_full_read_bl_guard3.py` at `09539502` of
`origin/research/506-s49-guard3-20261212`; the independent audit
`docs/research/full-read-bl-guard3-audit-506.md` at `b6abac8c` of
`origin/research/506-s49-g3audit-20261212`; and the repair at `46989143`
(commits `aacf677c` verifier, `46989143` note) of
`origin/research/506-s49-g3fix-20261212`. Also read: guard2
`docs/research/full-read-bl-guard2-506.md` at `2b72b616` of
`origin/research/506-s49-guard2-20261212` and its repair at `f040a206` of
`origin/research/506-s49-g2fix-20261212`. Exactly `epsilon = 1/20` symmetric
substitution; no other noise rate is considered. No Lean, no manuscript or
slide change, no merge, no GitHub post. This re-audit does not complete
milestone 2, does not discharge `X10'`, and claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Sources read and used at their accepted statements:
[composition-506.md](composition-506.md) and
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `C_506`, `N*`, `X2(c)`, `X5` items 1-4, `X10'`);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
(shared `VERIFY_u`, tags 0-9, with tag 10 `SHORT` and tag 11 anchor);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(Lemma 1.1, the `(GUARD)` statement, Theorem 2 polynomial `N*` bounds);
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) and
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
(tag 11); [full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md)
(tag 7); [x9-word-soundness-506.md](x9-word-soundness-506.md) (`U_aud'''`,
`C = 2^4149`). Guard2 and the guard3 note/audit live on other branches and are
cited as code paths, not links.

Companion finite verifier:
[`verify_506_full_read_bl_guard3_reaudit.py`](verify_506_full_read_bl_guard3_reaudit.py)
(standard library only; exact `Fraction`/integer arithmetic in every decision;
my own Gauss-Jordan channel inverse, my own window/run code; it imports
nothing from the shipped verifier; decimal printouts are labelled NUMERIC).
Recorded output is in Section 5.2.

Labels: **proved** (argument here), **imported** (proved in an accepted note
named), **verified finite** (exact bounded computation, evidence only unless
it is the whole content of a realisable witness), **finding** (re-audit
observation), **open**, **heuristic** (labelled scaling argument, not a proof),
**conjecture** (labelled, unproved).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorem G1c: MI stated exactly, conditional statement assumes exactly MI, crude condition `L <= 10` / fails `L >= 11`, exact ratio at `L = 18`, completeness unconditional including the corrected `h = L` UM variance | **PASS** |
| 2 | Proposition 3.3 (`L <= 17`) unconditional via `(F_w + 1/L) = 2/L`, every constant, `O(nL)` cost, scope-lock statement | **PASS with repair**: the proof assumes `g` primitive, which the theorem statement (all `|g| = L`) does not; the non-primitive case is true and is repaired in Section 2.3. The note also does not explicitly say that `L <= 17` alone misses the scope lock (Section 2.4). |
| 3 | Corollary 3.4c (shift `5 -> 25`, `C = 10^15`), audit items F2-F4, corrected Lemma 3.1 UM bound and the `A^300 C^300` counterexample, MI-UM route for `L <= 100000` | **PASS** |
| 4 | Propositions 5.1-5.2, tags 7/8/11, `U_aud'''` and `C = 2^4149` unchanged, `(GUARD)` still open, nothing open called proved | **PASS with a minor remark**: Proposition 5.1's UM acceptance step cites only the universal `Var <= 1/4`, whose union bound at `u = 3` is `0.172 > 2^-3`; the pair's exact variance closes it (Section 4.1). |
| 5 | Shipped verifier, own exact verifier, merge safety of guard3 + g3audit + g3fix into the newest `origin/optimal-noisy`, merge-commit counts | **PASS** (shipped `38 [ok]`, recorded output reproduced exactly; independent `19 [ok]`; cumulative `merge-tree` clean; `0` merge commits in every range) |

The repair answers the blocking audit finding F1 by restating what is actually
proved (a conditional theorem with the missing inequality explicit) rather
than by pretending the factor `L` is absent. No counterexample pair off `E_9`
at a certified `n >= C N*` is constructed by the audit, the repair, or this
re-audit; deciding MI in general remains open.

## 1. Theorem G1c (item 1)

### 1.1 MI is stated exactly

The guard (Definition 2.0) tests, for a candidate `g` with `|g| = L`:

- (UM) `|xbar_a - (lambda p_a(g) + 1/60)| <= tau_1`,
  `tau_1^2 = Lambda_1 u/(nL)`, `Lambda_1 = 256`;
- (LIN9) `|fhat_w - F_w(g)| <= tau_w`,
  `tau_w^2 = Lambda_9 (F_w(g) + 1/L)(u + B_w)/n`, `Lambda_9 = 10^4`,
  `B_w = ceil(log2(2/F_w(g)))`, for `w in supp_9(g)`.

`fhat_w` is the average of `n` iid `T_{i,w}` with `E fhat_w = f_w =
c_9(w;S)/h` (Lemma 1.1), and `xbar_a` is the average of `n` iid `X_{i,a}/L`
with noisy mean `lambda p_a(S) + 1/60` and per-read variance `sigma_a^2 =
Var_S(X_a/L)`.

The MI definition in Section 3.2 of the repair is, at a differing coordinate:

```
MI-UM(a): tau_1 <= gap_a/2  and
          n (gap_a/2)^2 / (2 sigma_a^2 + (2/3)(gap_a/2)) >= (u+1) ln 2,
MI-9(w):  tau_w <= gap_w/2  and
          n (gap_w/2)^2 / (400(f_w+1/L) + (2/3)(17/10)(gap_w/2)) >= (u+1) ln 2,
```

with `gap_a = lambda|p_a(S)-p_a(g)|`, `gap_w = |f_w-F_w|`. These are exactly
the Bernstein denominators: for a bounded variable with `|X| <= M`, variance
`sigma^2`, `P(|mean - E| >= t) <= 2 exp(-n t^2/(2 sigma^2 + (2/3) M t))`.
For UM, `X = X_a/L in [0,1]` so `M = 1`; for LIN9, `|T_w| <= alpha^9 < 17/10`
and `Var(T_w) <= 200(f_w+1/L)` (Lemma 3.1(2)), so `2 Var <= 400(f_w+1/L)` and
`(2/3) M t = (2/3)(17/10) t`. The two-sided factor `2` is exactly why the
exponent target is `(u+1) ln 2`: `2 exp(-(u+1) ln 2) = 2^-u`. **MI is stated
exactly, with no slack or missing factor** (verified by re-deriving both
displays; my verifier recomputes the channel constants they rest on).

### 1.2 The conditional statement assumes exactly MI and nothing hidden

The soundness clause assumes `S in C_506`, `L < |S| < 2L`, `B >= |S|`,
`n >= C_0 N*(B,L,2^-u)`, `|g| = L`, `not E_9(S,g)`, and that some differing
coordinate satisfies its MI. The proof uses:

1. acceptance implies the chosen coordinate's test passes;
2. `tau <= gap/2` turns that into `|estimate - population| >= gap/2`;
3. the Bernstein bound with the MI exponent.

Step 2 is the triangle inequality and step 3 is the MI exponent part; both are
exactly what MI supplies. `not E_9` is used only to know that a differing
coordinate exists (Lemma 3.2 supplies the universal gap, which MI then sharpens
at the actual gap). The universal variance bound `sigma_a^2 <= 1/4` is used
only to show that MI-UM's exponent part is automatic for `L <= 100000`
(Section 3.4); the theorem itself carries `sigma_a^2` in MI. Nothing else is
assumed. I checked the quantifiers: MI is per coordinate, and the theorem's
existential "some differing coordinate" matches the proof's "bound the
probability that that coordinate passes". **No hidden hypothesis.**

### 1.3 The crude universal condition

Using `(F_w + 1/L)(u + B_w) <= 3u` (checked pieces in verifier [C]) and
`h < 2L`, the note derives from `X5(2)` (which gives `n >= C_0 L^3 u/52500`,
because `B >= |S| > L` gives `B^4/L >= L^3`) the threshold

```
tau_w^2 <= Lambda_9 * 3 * 52500 / (C_0 L^3),
(gap_w/2)^2 >= 1/(64 L^4)   (since gap_w >= 1/(4L^2)),
```

so `tau_w < gap_w/2` would need `Lambda_9 * 3 * 52500 * 64 * L < C_0`, i.e.
`1.008 * 10^11 L < 2^40 = 1.0995 * 10^12`. This holds for `L <= 10`
(`10.08 < 10.995` in units of `10^11`) and fails for every `L >= 11`
(`11 * 1.008 = 11.088 > 10.995`). At `L = 18` the ratio is exactly

```
1.008*10^11 * 18 / 2^40 = 221484375/134217728 = 1.6501...
```

(verified: `1814400000000/1099511627776` reduces by `4096` and then `2` to
that fraction). Since Theorem G1c is stated for `L >= 18`, the crude condition
never applies there; the repair says so in the theorem and in Section 4.

### 1.4 Completeness is unconditional, including the corrected `h = L` UM variance

For `h = L` the read is the whole circle, so the clean letter count is
deterministic and `Var(X_a) <= 19L/400` (noise only); hence
`Var(X_a/L) <= 19/(400L) <= 3/(10L)`. At
`n >= C_G L(u + ln L)` the Bernstein linear term is at most `(1/10)/L`, and
the exponent is `>= 100u` over four letters. The LIN9 part is unchanged:
`Var(T_w) <= 200(F_w+1/L)`, the linear term is absorbed, and the exponent is
`>= 24(u+B_w)`, whose union over `supp_9(g)` is `<= 2^-u` using
`sum_w F_w = 1`. Both parts are independent of `h != L` statements: under
completeness `h = L`. **Completeness is unconditional.**

## 2. Proposition 3.3 (item 2)

### 2.1 Re-derivation

At order `k = L-1`, for primitive `g` the `L` cyclic `(L-1)`-mers are distinct
(if two windows of length `L-1` agree at starts differing by `d`, then
`g_t = g_{t+d}` for all `t` but one; on every cycle of `t -> t+d` one missing
edge still forces all edges equal, so `d` is a period, hence `gcd(L,d)` is a
period dividing `L`, contradicting primitivity). Hence `c_{L-1}(w;g) = 1`,
`F_w = 1/L` on the support.

Separation: `c_{L-1}(w;S)/h = 1/L` would force `c_{L-1}(w;S) = h/L`, not an
integer for `L < h < 2L`; so every support window differs, with clean gap
`|L c - h|/(Lh) >= 1/(Lh) >= 1/(2L^2)`.

Variance: a read has two `(L-1)`-windows, `T_w = (Z_0+Z_1)/2`, and
`E Z_x^2 <= 3 f_w + 3/50` (match factor `(3307/3136)^{L-1} <= (3307/3136)^16
< 3`, mismatch at most `3 * 59/3136 < 3/50`), so `Var(T_w) <= 4(f_w + 1/L)`.
Also `|T_w| <= alpha^{L-1} <= alpha^16 < 3`.

Completeness: at `h = L`, `f_w = F_w = 1/L`, `Var <= 8/L`,
`B_w <= 6` (`2L <= 34`). At `n >= C_G L(u+ln L)`,
`tau_w^2 <= (1/5)(u+B_w)/(L^2(u+ln L)) < 1/L^2`, so the Bernstein denominator
is `<= 16/L + 2/L = 18/L` and the exponent is
`>= (10^5/9)(u+B_w) >= 10000u`; at most `17` windows plus the UM test.

Soundness: `n >= C_0 N* >= C_0 L^3 u/52500`. With the sharp
`(F_w + 1/L) = 2/L`, `tau_w^2 <= 10^5 * 2 * 52500 (u+B_w)/(C_0 L^4 u)`, so
`tau_w < 1/(4L^2) <= gap_w/2` iff
`10^5 * 2 * 52500 * (u+B_w) * 16 < C_0 u`. At `u = 3`,
`B_w <= 6`: left side `<= 1.512 * 10^12 < 2^44 * 3 = 5.28 * 10^13`. The
Bernstein exponent is at least
`C_0 u/(52500 * 16 * 13 * L) >= 1000 u` for `L <= 17`.

The UM clause of soundness is not spelled out in the proposition's proof.
It follows for `L <= 17` from the unconditional UM threshold
(Section 1.3) and the MI-UM exponent route (Section 3.5), since
`17 <= 100000`.

Cost: per read at most `L` windows times `2` positions times `L-1 <= 16`
multiplications, an absolute constant since `L <= 17`; below the gate the test
rejects. `O(nL)`.

### 2.2 The constants for `L = 2..17`

I checked the sharp loop exactly for every `L = 2..17` (not just the endpoints):
`10^5 * 2 * 52500 * (3 + ceil(log2(2L))) * 16 < 2^44 * 3`. The worst case is
`L = 17`, `B_w = 6`: `1.512 * 10^12 < 5.28 * 10^13`, a margin of `34.9`. The
crude `3u` form fails from `L = 8`
(`10^5 * 3 * 52500 * 160000 * 7 < 1089 * 2^44 < ... * 8`), reproducing the
audit's finding and the repair's claim. The sharp factor is what removes the
extra `L`: with `F_w = 1/L`, `F_w + 1/L = 2/L` exactly.

### 2.3 The omitted non-primitive `g` case (repair)

The proposition claims both clauses of Theorem G1c "with no exceptional class"
for every `|g| = L`, but its separation proof assumes `g` primitive. If `g` is
not primitive, `c_{L-1}(w;g)` need not be `1` and `F_w` need not be `1/L`.

The case is nevertheless true. Let `g = q^r`, `q` primitive of length `m`
(`m <= L/2`, `r >= 2`). Suppose no tested coordinate differs, i.e.
`L c_S(w) = h c_g(w)` for every `w in supp(g)`. Writing `L = dL_1`,
`h = dh_1`, `gcd(L_1,h_1) = 1`, this forces `c_g = L_1 a_w` and
`c_S = h_1 a_w` with `sum a_w = d`; summing over the support gives
`sum_{w in supp(g)} c_S(w) = h_1 d = h`, so every window of `S` lies in
`supp(g)`. Every `(L-1)`-window of `g = q^r` is a window of `q^∞`, so
every window of `S` is. Consecutive windows overlap in `L-2 >= m-1`, and a
factor of length `m-1` of a primitive periodic word determines its phase;
hence `S` is a contiguous substring of `q^∞`, and being circular it is
`m`-periodic with `m | h`, so `S` is a power, contradicting `S in C_506`.
So some tested coordinate differs.

For that coordinate `gap = |L c_S - h c_g|/(Lh) >= 1/(Lh) >= 1/(2L^2)`
(the numerator is a nonzero integer), and `F_w + 1/L <= 2`,
`B_w <= ceil(log2(2L)) <= 6`. The sharp-margin check at `L = 17`, `u = 3`
becomes `10^5 * 2 * 52500 * 9 * 16 * 17 = 2.57 * 10^13 < 5.28 * 10^13`, so
the threshold part holds; the Bernstein exponent is at least
`n/(16 L^4 * 17) >= C_0 u/(52500 * 16 * 17 L) >= 13000` at `u = 3`, far above
`(u+1) ln 2`. My verifier exhausts the case exactly over the binary alphabet
for `L <= 7` (73812 candidate pairs, no agreement with a primitive `S`) and
checks the margin at `L = 17`. The general argument above is a proof by me,
not in the note.

### 2.4 Scope lock

A result for `L <= 17` alone does not meet the scope lock, which quantifies
over all `L >= 2`. The repair says so indirectly: the title and status say
`(GUARD)` is open and milestone 2 unsolved, Section 6.1 says **OPEN**, and
Section 9 says the conditional main theorem is `L >= 18`. But Section 9 only
states explicitly that the crude `L <= 10` range "does not meet the scope
lock"; it does not say that about the `L <= 17` range of Proposition 3.3. A
single sentence there would remove any reading that `L <= 17` plus conditional
`L >= 18` is close to a solution. **Finding: documentation gap, not a
mathematical one.**

## 3. Corollary 3.4c, F2-F4, Lemma 3.1, MI-UM (item 3)

### 3.1 Corollary 3.4c and the shift `5 -> 25` (F2)

`X2(c)` of [composition-506.md](composition-506.md) is
`N*(B,L,t+s) <= 5^{ceil(s/2)} N*(B,L,t)` for every `s >= 0`. With
`u = ceil(t) + 2` and `t = log2(1/delta) >= 3`, `s' = u - t in [2,3)`, so
`ceil(s'/2) in {1,2}` and `5^{ceil(s'/2)} <= 25`. The repair's `25` is correct
as an upper bound (it is `5` only at the endpoint `s' = 2`, so using `25` is
conservative). Completeness: `C N* >= C 10^{-8} L(t+ln L)` with
`C = 10^15` gives `10^7 L(t+ln L) >= C_G L(u+ln L)` since
`(u+ln L)/(t+ln L) <= 2` for `t >= 3`. Soundness: `C N*(delta) >=
(C/25) N*(2^-u) >= C_0 N*(2^-u)` since `C/25 = 4*10^13 > 2^40`. The `delta/4`
conversion is `2^-u <= delta/4`. All exact; my verifier checks the two
constant inequalities `25*2^40 < 10^15` and `2*10^8*10^6 < 10^15`.

### 3.2 `B_w` cost (F3)

`B_w = ceil(log2(2L/c_w))` is computed from the bit length of an integer at
most `2L`, i.e. in `O(log L)` word operations or less; Lemma 2.2 absorbs
`O(L log L) <= O(nL)` above the gate (`n >= L` there), and the gate is computed
before any `B_w`. **F3 addressed.**

### 3.3 Guard2 repair (F4)

`origin/research/506-s49-g2fix-20261212` is at `f040a206` (two commits on top
of `2b72b616`), so the repair the audit saw as an uncommitted working-tree
change is now committed. Guard3 quotes guard2 Theorem A at `C_ML(1/8) =
5.0308...` and Proposition 3.2 at `C_G = C_0 = 2^28`; both constants are
unchanged by the repair (the repaired guard2 note still displays
`C_ML = 6 ln 2 / ln(16/7) = 5.0308...` and `C_G = C_0 = 2^28`). I also ran the
repaired guard2 verifier: it ends `OK: all full-read B=L guard2 checks
passed`. Guard3 uses Proposition 3.2 only in the Section 6.1 combination
remark, so no guard3 conclusion depends on it. **F4 addressed.**

### 3.4 The corrected Lemma 3.1

The original bound `Var(X_a) <= 3L/10` for arbitrary `h` came from treating the
clean window count as hypergeometric. It is an arc count: for `h != L` the
length-`L` window is a contiguous arc of the circle, and its variance can be
`Theta(L^2)`. The repair's counterexample `A^300 C^300`, `L = 400`: I
recomputed the 600 arc counts independently and got exact variance

```
16667/3 = 5555.666...,   > L/4 = 100,
lambda^2 * 16667/3 = 4839.60... > 3L/10 = 120.
```

The corrected bounds `Var(X_a) <= 19L/400 + lambda^2 L^2/4` (Popoviciu on the
arc count) and `Var(X_a/L) <= 1/4` (range `[0,1]`) are valid. The `h = L` case
is unaffected because there the arc is the whole circle and the clean count is
deterministic; that is the only case completeness uses. **Correction verified.**

### 3.5 The MI-UM route

With `sigma_a^2 <= 1/4`, `gap_a >= 7/(15L^2)` and
`n >= C_0 L^3 u/52500`, the UM exponent is at least
`294 C_0 u/(236250000 L)`. Requiring it to exceed `(u+1) ln 2`, using
`ln 2 < 73/50` and `(u+1)/u <= 4/3` (`u >= 3`), gives a sufficient
`L <= 100000` (the repair's conservative check
`294 C_0 * 3/(945000000 * 100000) = 10.26 >= 5.84` passes; the exact
denominator would allow a larger range). This is a **partial** route: it
covers MI-UM whenever a letter differs, not MI-9, and UM soundness beyond
`L = 100000` stays conditional on the pair's variance. Correctly labelled as
such in Sections 3.2 and 9.

## 4. Propositions 5.1-5.2, tags, constants, open status (item 4)

### 4.1 Proposition 5.1

Reproduced independently: `|S| = 600`, `|T| = 400`, `T` primitive, `S`
primitive, all 600 cyclic 399-mers of `S` distinct (hence `S` has a singleton
own-length 400-fibre), orders 1..71 agree exactly, order 72 first differs at
`A C^70 A` (1 in `S`, 0 in `T`), and the clean `A^9`-count variances are
`5658007/7500 = 754.4009...` under `S` vs `9411/625 = 15.0576` under `T` with
equal mean `4508/25 = 180.32`. Hence `E_9(S,T)` and `Psi_9` accepts the wrong
`T` under `S` w.h.p.

One proof remark: the acceptance step says Lemma 3.1 concentration puts all
statistics inside their thresholds at `n >= C_G L(u+ln L)`. For LIN9 that is
the completeness argument (means agree) and is fine. For UM with `h = 600`,
Lemma 3.1 only gives `Var(X_A/L) <= 1/4` universally; at `u = 3`,
`n = C_G L * 9`, the exponent is `3.840` and the four-letter union bound is
`8 e^{-3.840} = 0.172 > 2^-3 = 0.125`, so the crude bound is short. The pair's
exact variance is `Var(X_A/L) = 531793/135000000 = 0.003939...`, giving
exponent `243.2`, so the claim is true. **Verified finite repair of a proof
detail; the proposition's statement is unaffected.**

### 4.2 Proposition 5.2

I rechecked the `k = 3` instance and a new `k = 5` instance
(`L = 30`, `h = 45`): orders `1..k` agree after normalisation, `S` has all
`(L-1)`-mers distinct, both words primitive. The general counting argument
(pure runs `3 c_j(r)` vs `2 c_j(r)`, boundary types `3` vs `2`, at most one
boundary for `j <= k`) is correct, and the `(L-1)`-window signature argument
(`L-1 = 4k+9 > 2(k+5)`) is correct. The remark delimits it to fixed-order
linear-marginal threshold guards. **PASS.**

### 4.3 Tags 7/8/11 and the constants

The note leaves tags 7, 8, 11 at their refuted full `(P-sound)` status (tag 7
from [full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md), tag 11
from [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md),
tag 8 from the anchor soundness audit and the `h = 2L` doubled family), and its
conditional table is explicitly conditional. `U_aud''' = {L < 400} u R4 u
W_R1 u H_gamma3 u W_band u H7^2` and `C = 2^4149` match
[x9-word-soundness-506.md](x9-word-soundness-506.md) Theorem 6.1 exactly, and
`125 * 2^40 < 2^4148 < 2^4149`. **Unchanged.**

### 4.4 Open status

`(GUARD)` for `L < h < 2L` is stated OPEN in Sections 0, 6.1 and 9; `X10'` is
stated open; Section 6.2 is labelled heuristic, 6.3 evidence/open, 6.4 a
proof-technique gap. The `E_9` refutation refutes the *test* `Psi_9`, not
`(GUARD)`. I found no sentence that promotes an open or heuristic item to
proved.

## 5. Verifiers, merge safety, merge commits (item 5)

### 5.1 Shipped verifier

`python3 verify_506_full_read_bl_guard3.py` at `46989143` runs in `0.16 s`
and prints `38 [ok]` lines ending `OK: all guard3 checks passed`. I compared
the output line by line with the block recorded in Section 8 of the repaired
note: **46 lines, identical** (38 `[ok]` plus the 6 NUMERIC lines and the
final line). The two former soundness lines are indeed replaced by the
factor-`L` failure checks and the sharp small-`L` loop.

### 5.2 Independent verifier

[`verify_506_full_read_bl_guard3_reaudit.py`](verify_506_full_read_bl_guard3_reaudit.py)
imports nothing from the shipped verifier. Recorded output 2026-12-12 (19
`[ok]` lines):

```
[ok] K rows sum to 1; M = K^{-1} by exact Gauss-Jordan is 59/56 diag, -1/56 off
[ok] E[M^2|match] = 3307/3136, E[M^2|mismatch] = 59/3136 (recomputed)
[ok] alpha^9 < 17/10, alpha^16 < 3, alpha^32 < 6; lambda^9>1/2, ^16>33/100, ^32>1/10
[ok] 2.7 < e < 2.8; ln2 in (0.693147,0.693148); 1/ln2 < 73/50 (exact series)
[ok] E9 pair: |S|=600=3L/2, |T|=L=400; T primitive; S primitive and all 600 cyclic 399-mers distinct => S in C506(400)
[ok] orders 1..71 agree exactly (c_j(S)*L == c_j(T)*h); order 72 differs (A C^70 A: 1 in S, 0 in T)
    NUMERIC clean A9-count under S: mean 180.320000 var 754.400933
    NUMERIC clean A9-count under T: mean 180.320000 var 15.057600
[ok] second-moment evidence (exact): equal means 4508/25, distinct variances 5658007/7500 vs 9411/625
[ok] E9-pair UM at u=3: crude Var<=1/4 union is short (8e^-3.840 = 0.172 > 1/8), exact Var(X_A/L) = 531793/135000000 gives exponent 243.2
[ok] fixed-order barrier instances k=3 (L=22,h=33) and k=5 (L=30,h=45): orders 1..k agree, S in C506, both primitive
[ok] crude universal condition: true at L=10, false at L=11 (and monotone); exact L=18 ratio 221484375/134217728 > 1
[ok] UM threshold: LAM1*52500*3600 < 49*C0 (tau_1 < gap/2 at C0=2^40), the factor L cancels
[ok] MI-UM exponent with Var<=1/4 is sufficient for L <= 100000, u >= 3 (exact)
[ok] small-L sharp loop L=2..17: tau < gap/2 at C0s=2^44; crude 3u form fails from L=8; exponent >= 1000u
[ok] non-primitive-g case (omitted in the note's proof): exact binary exhaustion L<=7 finds no agreement with a primitive S (73812 pairs); general argument in the re-audit note
[ok] non-primitive g margin: with F_w+1/L<=2, gap>=1/(2L^2), the check holds at L=17
    NUMERIC arc-count var (A^300 C^300, L=400) = 5555.666667
[ok] Lemma 3.1: counterexample A^300 C^300, L=400 has arc variance 16667/3 > L/4 and lambda^2*var > 3L/10; h=L case unaffected
[ok] gap-growth family: order-1 equal, F_{A9}->1/2, numerator 16; ratio exceeds 1 only at large m (100000) => no F_w-growing gap lemma
[ok] alt-defect family S in C506(L), p_A=1/2, Var_arc = 2/h exactly (m=50,200)
[ok] 125*2^40 < 2^4148 < 2^4149: U_aud''' and C = 2^4149 unchanged
OK: all independent guard3 re-audit checks passed
```

The finite parts are evidence for the finite instances only, except where a
witness is the whole content of a refutation (the `E_9` pair and the
`A^300 C^300` counterexample).

### 5.3 Merge safety

Cumulative `git merge-tree` into the newest `origin/optimal-noisy` (`2943c0b7`),
in the packet's order guard3, g3audit, g3fix: each step exits `0` with no
conflict output. The trees are `0ca50157...` (guard3), `d07a5805...` (then
g3audit), `e9d8ef13...` (then g3fix). Individually the three merges are also
clean (`0ca50157...`, `7f85af65...`, `664a4191...`).

### 5.4 Merge-commit counts

`0` merge commits in each range:
`origin/optimal-noisy..guard3`,
`origin/optimal-noisy..g3audit`,
`origin/optimal-noisy..g3fix`, and `guard3..g3fix`.
Commit counts are `1` (guard3), `3` (g3audit), `3` (g3fix), `2`
(guard3..g3fix), all ordinary single-parent commits.

## Findings

- **R1 (item 2, proof gap, repaired here).** Proposition 3.3's separation
  proof assumes `g` primitive; the proposition is stated for every `|g| = L`.
  The non-primitive case is true: Section 2.3's argument shows some tested
  coordinate differs with `gap >= 1/(2L^2)`, and the margin holds with
  `F_w + 1/L <= 2` (exact at `L = 17`). The note should add one sentence
  restricting or extending the proof.
- **R2 (item 4, minor proof detail).** Proposition 5.1's UM acceptance step
  uses Lemma 3.1's universal `Var <= 1/4`; the `u = 3` four-letter union bound
  is `0.172 > 1/8`. The pair's exact variance `531793/135000000` gives exponent
  `243.2`, so the statement is true; the note should cite the exact variance
  or a larger `u`.
- **R3 (item 2, documentation).** The note does not explicitly say that
  Proposition 3.3's `L <= 17` range alone does not meet the scope lock; it says
  this only for the crude `L <= 10` range.
- **R4 (PASS).** Theorem G1c's MI is exact and sufficient, the crude condition
  boundary and the `L = 18` ratio are exact, completeness is unconditional,
  Corollary 3.4c's shift `25` is correct, F2-F4 are addressed, Lemma 3.1's
  correction is valid, the MI-UM route is correctly partial, and
  Propositions 5.1-5.2, the tag statuses and the constants reproduce.

## Limitations

- I did not re-prove the imported `X5` items, Lemma 1.1, guard2 Theorem A or
  Proposition 3.2, or the tag-7/8/11 refutations; I checked their quoted
  statements against the source notes and ran the repaired guard2 verifier.
- The non-primitive-`g` general argument is my proof, not the note's; the
  finite exhaustion is binary and `L <= 7`.
- The UM exact-variance check is a finite computation for the displayed pair.
- No Lean, no milestone claim, no lower bound.

## Ledger

- **Question.** Re-audit the guard3 repair `46989143` (commits `aacf677c`,
  `46989143`) after the independent audit `b6abac8c`: is Theorem G1c's MI
  exact and sufficient, is completeness unconditional, is the crude boundary
  `L <= 10` / `L >= 11` (ratio `221484375/134217728` at `L = 18`) right, is
  Proposition 3.3 now unconditional for `L <= 17` with every constant and the
  `O(nL)` cost, are Corollary 3.4c and F2-F4 addressed, is Lemma 3.1's
  correction valid, is the MI-UM route correctly limited, are Propositions
  5.1-5.2 and the tag/constant bookkeeping unchanged, is `(GUARD)` still open,
  do the branches merge cleanly, and does the shipped verifier reproduce?
- **Result.** **Items 1, 3, 5 PASS; items 2 and 4 PASS with repair/remark.**
  Theorem G1c: MI is exactly the Bernstein condition (both parts), the
  conditional statement assumes nothing else, the crude condition holds only
  for `L <= 10`, and completeness is unconditional with the corrected `h = L`
  UM variance. Proposition 3.3: the sharp `(F_w+1/L) = 2/L` loop is exact for
  all `L = 2..17` and the cost is `O(nL)`; its proof omits non-primitive `g`,
  which is true and repaired (Section 2.3). Corollary 3.4c shift `25` is
  correct, F2-F4 are addressed, the `A^300 C^300` counterexample has arc
  variance `16667/3 = 5555.67`, and MI-UM is sufficient only up to
  `L = 100000`. Propositions 5.1-5.2 and the tag 7/8/11 statuses reproduce;
  `U_aud'''` and `C = 2^4149` are unchanged; `(GUARD)` and `X10'` remain open.
  The shipped verifier prints the recorded `38 [ok]` exactly; my independent
  verifier prints `19 [ok]`; the three branches merge cleanly in order into
  the newest `origin/optimal-noisy`; every range has `0` merge commits.
- **Epistemic class.** Independent re-audit: re-derived conditional-theorem
  constants, one exact finite counterexample recheck, one repaired proof case,
  one minor proof-detail repair, exact verifier reproduction and merge
  checks; no new theorem, no refutation, no lower bound.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; Definition P
  with Definition V; audited `X5` items 1-4 and Lemma 1.1; guard2 Theorem A
  and Proposition 3.2 at their repaired statements; the audited tag-7/8/11
  refutations.
- **Evidence.** Sections 1-5;
  `verify_506_full_read_bl_guard3_reaudit.py` (19 exact checks) plus the
  shipped verifier's 38; `git merge-tree` clean at every cumulative step;
  `0` merge commits in each range.
- **Failed approaches.** Attempting to turn MI failure at the `X5(2)`
  lower-bound scale into a counterexample: `N*` has no proved upper bound for
  `B > L` (`X5(5)` open), so a failure at `C_0 L^3 u/52500` does not contradict
  the theorem (same conclusion as the audit). Attempting to find a
  non-primitive `g` agreeing with a primitive `S`: none exists, and the
  general argument shows why. Attempting to close Proposition 5.1's UM step
  with the universal `1/4` variance: the `u = 3` union bound is short; the
  exact pair variance is needed.
- **Recommended next packet.** (i) Decide MI for `C_506` pairs off `E_9`:
  prove a differing small-count coordinate always exists, or exhibit a
  certified counterexample (needs an `N*` upper bound, `X5(5)`). (ii) Add the
  non-primitive-`g` sentence to Proposition 3.3 and the exact-variance (or
  larger-`u`) citation to Proposition 5.1. (iii) Second-moment guard: prove
  or refute a uniform population gap for an `O(nL)`-computable second-order
  statistic separating every `E_9` pair at `n >= C N*`. (iv) Strong-form
  uniformity over `4^L` candidates.
- **Branch and commit.** `research/506-s49-g3reaudit-20261212`, based on
  `origin/optimal-noisy` at `2943c0b7`; this note and
  `verify_506_full_read_bl_guard3_reaudit.py` are committed on it (signed) and
  pushed to origin. Not merged.
