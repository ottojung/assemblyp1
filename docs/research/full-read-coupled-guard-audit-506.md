# Independent audit of the `B = L` branch-coupled guard note: the exact gaps and the refutation stand; the McDiarmid step and two scope remarks need repairs (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-bgaudit-20261211`, base `origin/optimal-noisy` at
`6f9405f3` (the newest tip, pulled first; since the audited note's base
`0cc38c2b` the line only integrated the R1-coverage note and the audits of the
r2len and length-guard notes, so the statements used here are unchanged at
their cited scopes). The audited source is
`docs/research/full-read-coupled-guard-506.md` with
`docs/research/verify_506_full_read_coupled_guard.py`, fetched from
`origin/research/506-s49-blguard-20261211` at `6791e67d`; the audited branch
was not edited. The auditor wrote neither the audited note nor its verifier.
This audit settles no milestone, supplies no estimator, proves no general
lower bound and makes no Lean claim.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Context read on `origin/optimal-noisy` at `6f9405f3`:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V/`VERIFY_u`, `X5(2)`, `X5(3)`, `X2'(c)`, `X10'`);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(spike lemma, doubled family, `(GUARD)`, `N*(L+1,L,1/8) <= 36 L^5`,
`N*(2L,L,1/8) <= 160 L^5`);
[r2-length-composite-506.md](r2-length-composite-506.md) with
[r2-length-composite-audit-506.md](r2-length-composite-audit-506.md) (the
nearest-window statistic, `WinSep`, the gap lemma being adapted);
[full-read-dispatch-506.md](full-read-dispatch-506.md) with
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md) (R1
status of `A^(L-1)C`, Branch E, `(H)`);
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md) (balanced
four-block home class, slice `(P-sound)` at `C_0 = c_q = 2.4 x 10^12`);
[alignment-promise-check-506.md](alignment-promise-check-506.md) with
[alignment-promise-check-audit-506.md](alignment-promise-check-audit-506.md)
(verifier `V`, slice `(P-sound)` at `C_0 = 2 x 10^12`);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md) (home
class `H_q`, `(P-sound)` outside open); and
[r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md).

Companion finite verifier:
[`verify_506_full_read_coupled_guard_audit.py`](verify_506_full_read_coupled_guard_audit.py)
(standard library only, written from scratch for this audit, importing neither
the audited verifier nor any other shipped verifier; exact
`Fraction`/integer arithmetic, the only transcendental input a rigorous
rational bracket for `e` from the partial series). Recorded output in §7;
106 `[ok]` checks.

Labels: **proved** (argument in this audit), **imported** (proved in an
audited note), **verified finite** (exact bounded computation, evidence only),
**open**, **repair** (a statement that needs correction before it can be
used).

## 0. Verdicts

| # | Packet claim / audited item | Verdict |
|---|---|---|
| 1 | Exact gap `A^L C` vs `A^{L-1}C`: `(14/15)/(L+1) * [(59/60)^(L-1) + (19/20)^(L-1) - 1]`, negative for all `L >= 24` | **PASS** (§1, re-derived; first negative `L = 24` exact, bracket strictly decreasing) |
| 2 | Doubled family: gap `<= (392/225)(59/60)^(L-2)`, and the comparison with `N*(2L,L,1/8) <= 160 L^5` | **PASS** (§2; the sharper `(196/225)(59/60)^(L-2)` also holds; the import is audited and used exactly at `B = 2L`, `u = 3`) |
| 3 | One-sided test accepts the wrong candidate with probability `> 7/8` at `n = ceil(C0 N*)` for every fixed `C0`; McDiarmid step and constants | **PASS with a stated repair** (§3.1): the concentration is proved around the start-conditional mean, and deconditioning to `E_S[d_g]` needs a second term that is negligible only because the window means have range `< 1` (family 1) and `< 2` (family 2); the constants and the `> 7/8` conclusions stand |
| 3b | Two-sided-variant remarks | **PASS with a correction** (§3.3): the family-2 failure and the "not the r2len test" points are correct; "would fit under `X5(2)` at `B = L+1`" is false for fixed `C0` (it needs `C0 = Omega(L)` at the `X5(2)` scale) |
| 4 | `WinSep`-conditional gap at `C0 = 10^9` via `X5(2)`; no current `B = L` branch guarantees `WinSep` outputs | **PASS with a scope repair** (§4.1: the arithmetic is at `B > L`, i.e. `h > L`; at `h = L` the needed read count exceeds the cap for `C0 = 10^9` and `L >= 10^12`). The no-guarantee claim is **PASS** with explicit witnesses for all four branches (§4.3). The sub-claim that no `O(nL)` `WinSep` check is available is **corrected**: the check is a cyclic autocorrelation, `O(L^2)` exact (or `O(L log L)` by FFT), which is `O(nL)` at `n >= L` (§4.2) |
| 5 | Per-branch status: Euler refuted through this guard; blocks, alignment-`V`, near-periodic unchanged; `(GUARD)` open | **PASS** (§5, reconciled with the branch notes and their audits) |

No central claim of the audited note is a FAIL. The one gap in a proof step
(McDiarmid deconditioning) is repaired inside the note's own argument with
unchanged conclusions; two remarks are corrected; one arithmetic statement is
narrowed to the scope where its imported lower bound applies.

## 1. The exact gap for truth `A^L C` against candidate `A^{L-1}C`

I re-derived the whole computation independently.

**The distance formula.** Let `T = A^{L-1}C`, whose `L` windows are the
rotations of `T`, each with exactly one `C`. For a read `Y`,
`d_T(Y) = min_x Hamming(Y, W_x^T)`. A window of `T` has one `C` at some
position `p` and `A` elsewhere, so `Hamming(Y, v_p) = 1{Y_p != C} +
#{j != p : Y_j != A}`. Minimizing over `p` gives

```
d_T(Y) = n_nonA(Y) - 1{some C in Y} + 1{Y = A^L},
```

with `n_nonA = #{j : Y_j != A}`: choose `p` at a `C` if one exists (the `-1`
discount), else at a non-`A` position, else (all `A`) every `p` costs `1`.
**Proved** (this audit) and **verified finite** by exhaustion of `Sigma^L` for
`L = 4..7` (verifier block [B]).

**The window means.** For a clean window `w` with `c` letters `C` and `L-c`
letters `A`, `e(w) = E[d_T(Y)]`, `Y ~ K^{tensor L}(., w)`. Each coordinate of a
noisy copy of an `A` is `A` with probability `19/20`, `C` with `1/60`, other
with `1/30`; of a `C`: `C` with `19/20`, `A` with `1/60`, other with `1/30`.
Hence

```
E[n_nonA] = (L-c)/20 + c(59/60),
Pr[no C]  = (59/60)^{L-c} (1/20)^c,
Pr[Y=A^L] = (19/20)^{L-c} (1/60)^c,
e_c = (L-c)/20 + c(59/60) - 1 + (59/60)^{L-c}(1/20)^c + (19/20)^{L-c}(1/60)^c.
```

This depends only on `c` (all three statistics are symmetric in positions of
the same letter type). **Proved**; **verified finite** against exhaustive
enumeration for `L = 4..6` and against every `A`/`C` window with one and two
`C`'s at `L = 5` (verifier block [C]).

**The family.** `S_1 = A^L C` has `h = L+1` windows: one `A^L` and the `L`
rotations of `T`. Since every window of `T` has one `C`, `E_T[d_T] = e_1`, so

```
E_{S_1}[d_T] - E_T[d_T] = (e_0 + L e_1)/(L+1) - e_1 = (e_0 - e_1)/(L+1).
```

Now `e_0 - e_1 = (14/15)[(59/60)^{L-1} + (19/20)^{L-1} - 1]`, because
`(59/60) - 1/20 = (19/20) - 1/60 = 14/15` and `1/20 - 59/60 = -14/15`. Hence

```
gap_1(L) = (14/15)/(L+1) * [ (59/60)^{L-1} + (19/20)^{L-1} - 1 ].     (1)
```

**Proved**; **verified finite** by exact window summation for
`L in {4,5,6,10,24,100,1000}` (verifier block [D]).

**The sign.** The bracket is strictly decreasing in `L` (both terms strictly
decrease) and tends to `-1`, so once negative it stays negative and
`gap_1(L) in (-(14/15)/(L+1), 0)`. The first negative is exactly `L = 24`:
the bracket is `> 0` at `L = 23` and `< 0` at `L = 24` (exact rational
evaluation), and it is `< 0` for all `24 <= L < 500` by exact evaluation plus
the monotonicity argument. This confirms **Theorem 2** of the audited note.
The r2len-type claim `gap >= L/(4|S|) > 0` is indeed false for a general
length-`L` candidate; the sign itself is reversed.

## 2. The doubled family and the `N*(2L)` comparison

**Window counts.** For `b >= 8`, `L > 2b+2`, `a = 2L-2-b`,
`S = A^a C A^b C` (length `2L`): a length-`L` window contains both `C`'s iff it
covers the short `C`-to-`C` arc of length `b+1`, which happens for
`L-(b+1)` starts; it contains no `C` iff it lies in the long `A`-run, of
length `a`, giving `a-L+1 = L-b-1` starts. So

```
n_0 = n_2 = L-b-1,   n_1 = 2L - 2(L-b-1) = 2b+2.
```

**Verified finite** for `(L,b) in {(19,8),(25,8),(30,9),(40,12),(100,8)}`
(verifier block [E]); primitivity at the same spots. Class membership
`S_{L,b} in C_506(L)` is imported (blsound Lemma 4.1, audited PASS).

**The gap.** `E_S[d_T] - E_T[d_T] = [n_0(e_0-e_1) + n_2(e_2-e_1)]/(2L)` with
`n_0 = n_2`. From the closed forms,

```
e_0 - e_1 = -(14/15) + (14/15)[(59/60)^{L-1} + (19/20)^{L-1}],
e_2 - e_1 =  (14/15) - (7/150)(59/60)^{L-2} - (7/450)(19/20)^{L-2},
```

(the `O(1)` terms cancel: `(14/15)(59/60) - 7/150 = (14/15)(19/20) - 7/450 =
196/225`), so

```
gap_2(L,b) = ((L-b-1)/(2L)) * (196/225) * [ (59/60)^{L-2} + (19/20)^{L-2} ].   (2)
```

**Proved**; **verified finite** by exact window summation at the five spots
(verifier block [E]).

**The bound.** Since `(L-b-1)/(2L) < 1/2` and `(19/20)^{L-2} <=
(59/60)^{L-2}`,

```
gap_2 <= (196/225)(59/60)^{L-2} <= (392/225)(59/60)^{L-2}.
```

The audited note states the second (weaker) form; the first is what the proof
actually gives. Both are **proved**; exact spots at `L = 100, 200, 400, 1000`
(verifier block [E]). In particular `gap_2 < 1/8 = L/(4|S|)` for all large
`L`.

**The import and its scope.** `N*(2L,L,1/8) <= 160 L^5` is Theorem 2 of
[full-read-length-guard-506.md](full-read-length-guard-506.md), independently
audited PASS in
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
§1.2. Its scope is `B = 2L`, `u = 3` (`delta = 1/8`), exactly the case used:
the doubled truth has `|S| = 2L`, so `B = 2L` is the strongest (smallest-`n`)
promise, and `1/8 = 2^-3`. I re-derived its exponent inequality: with
`unit >= 1/(4L^2)`, `D >= (98/225)/(16L^4) = 49/(1800L^4) >= 1/(37L^4)`
(`49*37 = 1813 >= 1800`), at most `2*4^{2L}` rivals and `n = 160L^5`,
`nD >= (160/37)L >= (4L+4) ln 2` (endpoint `L = 2`: `160/37 >= 6 ln 2` with
`ln 2 < 0.693148`, slope `160/37 >= 4 ln 2`) (verifier, final block). The
import is thus used at its audited scope, not beyond it.

## 3. The one-sided purity test at the `N*` scale

### 3.1 The McDiarmid step: PASS with a stated repair

The test of the audited §2 takes `m'` fresh test reads (`m' <= n_b/L`), `m'`
simulated reads from `q_g`, and accepts iff `Dbar <= Ehat + 2 tau` with
`tau = sqrt(25L/m')`.

**Re-derived.** Condition on the latent starts `Z_1..Z_{m'}` of the test
reads. The noise coordinates are independent given the starts, and one noise
coordinate changes one `d_i` by at most `1`, hence `Dbar` by at most `1/m'`.
McDiarmid over the `m'L` coordinates gives, for the start-conditional mean,

```
Pr[ Dbar - (1/m') sum_i e(w_{Z_i}) >= t | starts ] <= exp(-2 m' t^2 / L).
```

**The repair.** The audited Lemma 2.1 states this directly around
`E_S[d_g]`. But `(1/m') sum_i e(w_{Z_i})` is a random average over `m'` iid
uniform windows of `S`, with mean `E_S[d_g]`; deconditioning costs a second
term. If `R = max_w e(w) - min_w e(w)`, Hoeffding over the starts gives

```
Pr[ (1/m') sum_i e(w_{Z_i}) - E_S[d_g] >= t ] <= exp(-2 m' t^2 / R^2),
```

so `Pr[Dbar - E_S[d_g] >= t] <= exp(-2m't^2/L) + exp(-2m't^2/R^2)`. In
general `R <= L` (`e in [0,L]`), and at `t = tau` the second term is
`exp(-50/L)`, which is `> 1/2` at `L = 400`: **the general statement is not
established by the audited proof** (verifier block [H]).

For the two families where the lemma is used, `R` is small:

* family 1 (`S_1 = A^L C`): windows have `0` or `1` `C`, `R = |e_0-e_1| < 1`
  (numerically `0.448...` at `L = 50`);
* family 2 (`S_{L,b}`): windows have `0`, `1` or `2` `C`,
  `R = e_2 - e_0 = 28/15 - (7/150)(59/60)^{L-2} - (7/450)(19/20)^{L-2} -
  (14/15)[(59/60)^{L-1}+(19/20)^{L-1}] < 28/15 < 2`.

Then the start term at `t = tau` is `exp(-50L/R^2) <= exp(-12.5 L)`, and at
`t = tau/2` it is at most `exp(-3.125 L)`; both are far below `1/16` for every
`L >= 1` (verifier block [H]). The conclusions below therefore stand with
the two-term form of the concentration. For the simulated reference `Ehat`
no repair is needed: every window of `T` has one `C`, so `e` is constant on
`W_T` and the conditional mean of `Ehat` is exactly `E_g[d_g]`.

### 3.2 Constants and the `> 7/8` conclusions

**Proved** (this audit), using §3.1.

* *Family 1.* The mean of `Dbar - Ehat` under `S_1` is `gap_1 < 0`. Rejection
  needs `Dbar - Ehat > 2 tau`, i.e.
  `(Dbar - E_{S_1}) + (E_T - Ehat) > 2 tau - gap_1 > 2 tau`; one summand
  exceeds `tau`, so rejection has probability at most
  `2 exp(-50) < 1/8`. The test accepts at every `m' >= 1`.
* *Family 2.* The mean gap `gap_2 > 0` is at most
  `(392/225)(59/60)^{L-2}`. At `n = ceil(C0 N*(2L,L,1/8))` the §2 import
  gives `n <= 160 C0 L^5 + 1`, hence `m' <= n/L <= 160 C0 L^4 + 1` and
  `tau >= sqrt(25/(160 C0+1)) L^{-3/2}`. Since
  `(59/60)^{L-2} L^{3/2} -> 0`, `gap_2 <= tau` for all `L >= L_0(C0)`; exact
  spots `(C0,L) = (1,800), (10^8,2000), (10^8,10^4)` (verifier block [I]).
  Rejection then needs one summand to exceed `tau/2`, probability at most
  `2 exp(-25/2) < 1/8` (with the start repair, `4 exp(-25/2) < 1/8`).
* Both constants are exact: `2 exp(-50) < 1/8` because `e > 27/10` and
  `(27/10)^50 > 16`; `2 exp(-25/2) < 1/8` because `(27/10)^25 > 2^12 > 2^8`
  (verifier block [A]).

So for every fixed `C0` and all large `L` the adapted one-sided test accepts
the wrong candidate with probability at least `1 - 2exp(-25/2) > 7/8`.
Majority blocking over `nb = 4` blocks at `u = 3` changes only a union bound
(`4 * 2 exp(-25/2) < 1/8`), as the audited note says. **Theorem 4 stands.**

### 3.3 The two-sided-variant remarks: one correction

The audited §4 remark says the two-sided variant `|Dbar - Ehat| <= 2 tau`
would fix family 1 at polynomial scale, needing
`m' = Omega(L/gap_1^2) = Omega(L^3)`, "which would fit under `X5(2)` at
`B = L+1` with a large `C0`", but still fails family 2.

* The family-1 requirement is right: with `|gap_1| <= 14/(15(L+1))`,
  detection at constant error needs `tau <= |gap_1|/4`, i.e.
  `m' >= (22500/49) L (L+1)^2`.
* The "fits under `X5(2)`" parenthetical is **not correct for fixed `C0`**.
  At `B = L+1` the cap is `m' <= n/L`, and at the `X5(2)` scale
  `n = C0 N* >= C0 c_B (L+1)^4 * 3/L` gives only
  `m' <= 3 C0 c_B (L+1)^4/L^2`. Comparing at `L = 1000`, `C0 = 10^9`:
  needed `4.60 x 10^{11}` vs cap `5.74 x 10^{10}` (exact, verifier block
  [K]) — `C0` must be `Omega(L)` at that scale. If `N*` is much larger than
  its lower bound the fixed-`C0` cap can be larger, so the remark is not
  refuted as a statement about the unknown `N*`; it is simply not established
  from `X5(2)`.
* The family-2 failure is right: if `gap_2 <= tau` then on the deviation
  event `|Dbar - Ehat| <= |mean| + tau <= 2 tau`, so the two-sided test still
  accepts with probability `> 7/8`.
* "It is not the r2len purity test" is right: the r2len test is one-sided,
  `Dbar <= Ehat + 2 tau`.

The audited note itself labels this a remark, "no two-sided or reweighted
variant is proved or refuted here in general", so the correction is to the
parenthetical, not to a claimed theorem.

## 4. The `WinSep`-conditional slice and the branch-output question

### 4.1 The conditional gap and the `C0 = 10^9` arithmetic: PASS with a scope repair

Lemma 6.1 re-runs r2len §5 with `J = L` under the hypothesis
`WinSep(2/5 - 1/L)` on the candidate `g`. I checked the `J`-dependent inputs:
the `delta`-sequence argument needs only `WinSep` and `h >= L`; `eps_L =
J L 2^{-(109/1000)L+6/5}` is smaller at `J = L` than at `J <= 4L2^{L/25+1}`;
the TV term `(50/7) delta-bar J^2 2^{-L/3} <= delta-bar/1000` holds at
`J = L` since `L^2 2^{-L/3}` is astronomically small at `L = 400`; the
`P(P+1)/2 >= L` threshold needs `L >= 4650/49`. So the gap
`E_S[d_g] - E_g[d_g] >= delta-bar/4 >= L/(4h)` is **proved** in this audit
from the r2len argument (whose `5.2(a)` proof is repaired in its own audit),
at the stated hypothesis. It is a conditional statement: it applies to no
current branch output (§4.3).

**Sample arithmetic.** With gap `>= L/(4h)`, `tau <= gap/4` is
`m' >= 6400 h^2/L` (exact: `25L/m' <= L^2/(256h^2)`; verifier block [J]), and
then the McDiarmid exponent is `m' gap^2/(8L) >= 50 >= ln 20`. The cap
`m' <= n_b/L` needs `n_b >= 6400 h^2`, i.e. `n >= 6400(u+1)h^2` over
`nb = u+1` blocks, and `6400(u+1) <= 20000u` for `u >= 3`. Using `X5(2)` at
`B > L`,

```
n >= C0 N* >= C0 c_B B^4 u/L >= C0 c_B h^4 u/L,
```

and `C0 c_B h^2/(20000 L) >= C0 c_B L/20000 >= 1` for `C0 = 10^9`
(`10^9 * (1/52500) * 2 / 20000 = 1.904...`; `C0 = 10^8` gives `0.19 < 1`).
This is correct as **exact arithmetic** (verifier block [J]).

**Scope repair.** `X5(2)` is the `B > L` bound. The argument silently uses
`B >= h > L`; at `h = L` (the `B = L` slice) it does not apply, and `X5(3)`
gives only `N*(L,L,delta) <= 15000 L(u+ln L)`. At `h = L` the gap is
`L/(4h) = 1/4`, but `m' >= 6400L` is still needed, so `n >= 6400L^2` reads
are needed. At `n = C0 N* <= C0 * 15000 L(u+ln L)` (using the `X5(3)` upper
bound) and `C0 = 10^9`, the cap is `m' <= C0*15000(u+lnL)`; at `L = 10^12`
this is `4.65 x 10^{14} < 6.4 x 10^{15} = 6400 L` (using `ln 10^12 < 28`,
which follows from `e > 27/10` and `(27/10)^28 > 10^12`; verifier block [J]).
So the sentence "`C0 = 10^9` suffices uniformly" should read "uniformly in
`B > L`"; the `h = L` slice is the one already covered separately by the
branches' own slice arguments, and it is not repaired by this test at fixed
`C0`.

### 4.2 Checking `WinSep`: correction

The audited §6 says checking `WinSep` "by pairwise window distances costs
`O(L^3)`, which is not `O(nL)` at the sharp completeness scale", and that no
`O(nL)` check is supplied.

`WinSep(g)` is `min_{x != y} Hamming(rot^x g, rot^y g) >= 2L/5 - 1`, and by
rotation invariance `Hamming(rot^x g, rot^y g) = Hamming(g, rot^{y-x} g)`. So
the check is `min_{d != 0} Hamming(g, rot^d g) >= 2L/5 - 1`, a cyclic
autocorrelation of the four letter indicators: `O(L^2)` exact integer work
naively, `O(L log L)` by FFT (verifier block [F] checks the identity on
several words). Since `n >= L` is a guard of every `B = L` branch,
`O(L^2) <= O(nL)`: an
`O(nL)` `WinSep` check is elementary, and the `O(L^3)` figure is only the
naive pairwise method. The real obstruction is not the check but §4.3.

### 4.3 No current `B = L` branch guarantees `WinSep` outputs: PASS with witnesses

`WinSep` is a strong separation (`~2L/5`); each `B = L` branch has a home-class
truth whose successful output is far from it:

| branch | witness in its home class | window distance |
|---|---|---|
| dispatch Euler (R1) | `T = A^{L-1}C` (R1, imported/verified) | `2` (exact), `2 < 2L/5-1` for `L >= 8` |
| blocks ACAG | `A^400 C^400 A^400 G^400`, `L = 1600` | shift `1`: `4` (exact), `4 < 639` |
| near-periodic | `T = A^{L-1}C` (`p = 1`, defect `1`, `L >= 2000` satisfies the `H_q` arithmetic) | `2` |
| alignment `(H)` | explicit `L = 100` truth below | `38 < 39` |

The alignment witness is the primitive length-100 word

```
CGCTGGGCTGGCCCGGCAGCGCTTAAGCGGCAGCCCTAAGAGTTGGTGCCCTCTTGGCGGGCGCA
GCTGCGTTAAACCTGAATCCGGAACATTTAGCGCT
```

constructed and checked by the audit: it satisfies `(H)` with
`k_a = 5`, `beta = 29/813` (every shift has `W_d <= L/10`), every `9`-mer
out-degree is `1` (so its `L`-spectrum graph is a single cycle and it is in
`C_506(100)`), and its minimum window distance is `38 < 2*100/5 - 1 = 39`
(all exact, verifier block [G]). On such a truth the alignment branch, when it
succeeds, returns `[S]` itself, which is not `WinSep`. So no audited branch
guarantees `WinSep` outputs. (For the blocks word the audited note's
parenthetical says distance `2` at a shift-one boundary; the exact shift-one
distance is `4`, still far below the threshold. This is a wording repair.)

## 5. Per-branch status and `(GUARD)`

Reconciled against the branch notes and their audits at `6f9405f3`:

| `B = L` branch | slice `(P-sound)` | after this coupled test |
|---|---|---|
| dispatch Euler (R1) | proved on slice; full refuted (blsound Thm 5, audited with a verifier repair) | **Euler stays refuted**, now also through the guard: `[T]` is output under `S_{L,8}` w.p. `-> 1` and the test accepts it w.p. `> 7/8` (§3). No `C0` repairs it |
| alignment + `V` | `C_0 = 2 x 10^12`, `h = L` slice only (audited) | **unchanged**: not upgraded; `V`'s `(P-sound)` for `h > L` open; the branch is not a Definition-P branch for `(H)\setminus R1` output |
| blocks ACAG | `C_0 = c_q = 2.4 x 10^12`, `h = L` slice only (audited) | **unchanged**: not upgraded, not refuted; its pair-vector self-check on long truths is unanalyzed |
| near-periodic | open even outside the home class (audited) | **unchanged**: not upgraded; `T` is in its home class and non-`WinSep` |
| `(GUARD)` | — | **stays open** |

The `(GUARD)` statement of
[full-read-length-guard-506.md](full-read-length-guard-506.md) §6 is still the
missing interface; the coupled note refutes one statistic, not the general
guard. The per-branch lines match the audited sources; no branch is upgraded,
and no new refutation beyond Euler's is claimed.

## 6. Corrections summary

1. **McDiarmid deconditioning** (§3.1): the audited Lemma 2.1's proof bounds
   the start-conditional mean. Add the start-average term
   `exp(-2m't^2/R^2)`; on the two families `R < 1` resp. `R < 2`, so the term
   is at most `exp(-12.5L)` at `t = tau`. Conclusions unchanged.
2. **Two-sided remark** (§3.3): the family-1 rescue does not fit at
   `B = L+1` with fixed `C0` at the `X5(2)` scale; it needs `C0 = Omega(L)`.
3. **Doubled-family bound** (§2): the proof gives the sharper
   `(196/225)(59/60)^{L-2}`; the stated `(392/225)` bound is valid.
4. **`WinSep` arithmetic scope** (§4.1): `C0 = 10^9` is justified for
   `B > L` (`h > L`) via `X5(2)`; at `h = L` it fails for large `L`.
5. **`WinSep` check** (§4.2): `O(L^2)` exact (autocorrelation), hence
   `O(nL)` at `n >= L`; the `O(L^3)` figure is the naive method only.
6. **Blocks witness** (§4.3): shift-one window distance is `4`, not `2`.

## 7. Finite verifier

`python3 docs/research/verify_506_full_read_coupled_guard_audit.py`
(standard library only; exact `Fraction`/integer arithmetic; `e` bracketed by
its partial series). Blocks: [A] channel constant and `e` bracket; [B] the
`d_g` formula by exhaustion (`L = 4..7`); [C] the `e_c` closed forms by
exhaustion and `C`-count independence (`L = 4..6`, spots at `L = 5`);
[D] the family-1 gap formula, first negative `L = 24`, monotone bracket;
[E] doubled-family primitivity, window counts, gap formula, both exponential
bounds and `< 1/8`; [F] the `WinSep`/autocorrelation identity and the
`O(L^2)` vs `O(L^3)` work comparison; [G] the non-`WinSep` witnesses of §4.3,
including the `(H)` truth; [H] McDiarmid exponents and the deconditioning
repair; [I] `gap_2 <= tau` at exact spots and the needed-`m'` comparison at
`L = 2000`; [J] the `WinSep`-conditional arithmetic and the `B = L` scope;
[K] the two-sided family-1 comparison; and the `N*(2L)` exponent inequality.
Recorded output 2026-12-11:

```
OK: all full-read-coupled-guard audit checks passed
```

(106 `[ok]` checks; the audited verifier at `6791e67d` was also re-run
unchanged: 62 checks, `OK: all full-read-coupled-guard checks passed`.)

## Ledger

- **Question.** Is the `B = L` coupled-guard note
  (`full-read-coupled-guard-506.md` at `6791e67d`) correct in (1) the exact
  family-1 gap and its sign threshold, (2) the doubled-family exponential gap
  and the `N*(2L) <= 160 L^5` comparison, (3) the one-sided-test refutation at
  `n = C0 N*` (McDiarmid step and constants) and its two-sided remarks,
  (4) the `WinSep`-conditional slice at `C0 = 10^9` and the claim that no
  `B = L` branch guarantees `WinSep` outputs, and (5) the per-branch status
  with `(GUARD)` open?
- **Result.** Yes on all five, with repairs. (1) PASS. (2) PASS (sharper bound
  available). (3) PASS with the McDiarmid deconditioning repaired; the
  two-sided-remark parenthetical corrected. (4) PASS with the `B > L` scope
  of the `C0 = 10^9` arithmetic; the `WinSep`-check sub-claim corrected
  (`O(L^2)`); the no-guarantee claim confirmed with explicit witnesses for
  all four branches. (5) PASS: Euler remains refuted through the guard,
  blocks, alignment and near-periodic unchanged, `(GUARD)` open. No central
  claim is a FAIL.
- **Epistemic class.** Independent audit: re-derived proofs, exact finite
  arithmetic, source/status reconciliation. Imported audited facts
  (`X5(2)`, `X5(3)`, `N*(2L) <= 160 L^5`, r2len's gap argument at its repaired
  scope, blsound's class memberships) are used only at their audited scopes.
  No Lean, no new estimator, no lower bound, no milestone.
- **Assumptions.** The #506 benchmark and scope lock; exactly
  `epsilon = 1/20`; Definition P/V with `N*` comparator knowing `B` not `h`;
  the audited sources at their corrected statements; McDiarmid, Hoeffding
  and the r2len `WinSep` gap proof at its audited repair.
- **Evidence.** The audited note and verifier at `6791e67d` (verifier re-run:
  62 checks pass); the context notes and audits listed in the header at
  `6f9405f3`; `verify_506_full_read_coupled_guard_audit.py` (106 exact
  checks); the derivations in §§1-5.
- **Failed approaches.** Reading Lemma 2.1 as proved around `E_S[d_g]` (the
  conditional mean is not `E_S[d_g]`; the general deconditioned bound is
  useless and only the small window-mean range rescues the two families);
  reading `X5(2)` as available at `B = L` (`h = L` slice not covered by
  `C0 = 10^9`); taking the `O(L^3)` pairwise `WinSep` cost as the only option
  (the autocorrelation is `O(L^2)`); the shift-one block-window distance
  claim `2` (exact count `4`); treating the two-sided variant as fitting at
  `B = L+1` with fixed `C0` (needs `C0 = Omega(L)` at the `X5(2)` scale).
- **Recommended next packet.** (i) Attack `(GUARD)` with a statistic whose
  mean gap is uniform over length-`L` candidates, or prove branch-specific
  abstention of the blocks branch on long truths; (ii) decide whether an
  anti-concentration statement closes all `Dbar`-only threshold variants;
  (iii) apply the six corrections of §6 to the audited note (one-line except
  the McDiarmid repair).
- **Branch and commit.** `research/506-s49-bgaudit-20261211`; this note and
  `verify_506_full_read_coupled_guard_audit.py` are committed on that branch
  (signed commits). The audited branch
  `research/506-s49-blguard-20261211` at `6791e67d` was not edited.
