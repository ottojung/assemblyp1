# Independent audit of the repaired promise composition note (`composition3-promise-506.md`) (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-c3audit-20261211`. The auditor wrote neither the audited
note nor its verifier. The audited object is
`docs/research/composition3-promise-506.md` together with
`docs/research/verify_506_composition3.py` at commit `11c86b7` of
`origin/research/506-s49-compose3-20261211`. The audited branch was not
edited. Context was read on `origin/optimal-noisy` at `af0df30`:
[composition2-promise-506.md](composition2-promise-506.md) with
[composition2-audit-506.md](composition2-audit-506.md),
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P, selector `X3'`),
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) with
[nstar6-audit-506.md](nstar6-audit-506.md),
[nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md) with
[nstar7-audit-506.md](nstar7-audit-506.md),
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) with
[nstar8-audit-506.md](nstar8-audit-506.md), and
[full-read-dispatch-506.md](full-read-dispatch-506.md) with
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md). This
audit settles no milestone, supplies no estimator, proves no lower bound,
and makes no Lean claim.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly
`epsilon = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Companion finite verifier:
[`verify_506_composition3_audit.py`](verify_506_composition3_audit.py)
(standard library only; exact integer and `Fraction` arithmetic, with
rational `atanh` brackets for every logarithm and an independent
all-positive series for `ln 2`). It is an independent re-implementation:
it imports neither the audited verifier nor any branch verifier.

## 0. Verdicts

| # | Claim of the audited note | Verdict |
|---|---|---|
| 1 | Removal of the scheduled `BOUNDEDDEFECT`/`SPARSELAG` calls | **PASS** |
| 2 | `VERIFY_u` at exponent `u` (Definition V) | **PASS** |
| 3 | Lemma G (guard inactivity under the promise) | **PASS** |
| 4 | Output length bounded by branch work, not by `U` | **PASS** |
| 5 | `h`-correct relabelling of the subclass branches | **PASS** |
| 6 | Repaired `ln 2` bracket | **PASS** |
| 7 | Theorem 3.1'' and its conditional statement | **PASS** |
| 8 | Silent mis-decoding witness `A^198 C`/`A^199 C` at `L = 3` | **PASS** (independently recomputed: `KL in [3.9716e-8, 3.9716e-8]`, mean gap `2.6669e-4`) |
| 9 | Cross-length `(US)` not needed; only `X5` items 1-4 used | **PASS** |
| 10 | `(US)` would not give `X5(5)` without a `4^B` union bound | **PASS with a stated numerical repair**: the exponent cost of `4^B` truths is `2B`, not `B` |
| 11 | Status-table rows citing nstar8 and the `B=L` dispatch as UNAUDITED | **FAIL as written at `af0df30`** (both are now audited); corrected labels in §5 |
| 12 | Status-table row "same-length `(US)`: `8 lambda^4 L/B^4` for every `k*`" | **PASS with a stated repair**: nstar6 gives `8 lambda^4/h^2` only for `k* >= 2`; `k* = 1` gives `2 lambda^2/h^2` |
| 13 | Smallest open set and its order | **PASS with stated qualifications** |
| 14 | Audited finite verifier | **PASS** |

Headline: **the repaired composition is correct.** Definition V closes the
verifier interface, Lemma G closes the guards, the schedule now charges only
calls that have obligations, and Theorem 3.1'' is a valid conditional
implication from the five full-home-class branch obligations to the target
`T`. What remains is status-bookkeeping: the note predates the audits of
nstar8 and of the `B=L` dispatch (both now on `origin/optimal-noisy`), and
one yardstick row overstates the same-length constant at `k* = 1`. None of
these repairs changes Theorem 3.1''.

## 1. The repairs of `composition2-audit-506.md` §8

The audit's §8 lists six corrected statements. I re-derived each against
the audited note.

### 1.1 Removal of the sparse calls

Composition2 scheduled `BOUNDEDDEFECT` and `SPARSELAG` whenever `U >= L`,
with no home class in `C_506`, no (P-sound)/(P-complete) clauses, and
constants that did not enter `C`; the selector's union bound charges every
scheduled call. The audited note removes both calls from §2.2 and records
the reasoning in §4.6. The five remaining top-level families are
`FULLREAD`, `DENSEPREFIX`, `MONOTONELAP`, `NEARFULL`, `MIDDLEBAND`, and the
home classes `H_6`-`H_10` still partition `{h >= L}` by `X4`, so the
covering hypothesis is not weakened. The alternative (obligations
`X9a'`/`X9b'`) is correctly described as an interface with empty content,
since the sources supply neither home classes nor scales. **PASS.**

### 1.2 `VERIFY_u` and Definition V

The audit asked for `VERIFY` to be defined as part of the branch interface
and called at the branch exponent `u`, not at `ti`. The audited note's
Definition V (§3.2) makes `VERIFY_u`, for every integer `u >= 3`, a fixed
deterministic predicate on `(C, Y_1..Y_n, L)` with worst-case `O(nL)`
word-RAM work; a branch run at exponent `u` returns `ABSTAIN` or a pair
`(g,C)` that `VERIFY_u` accepts; and **no soundness is assumed of
`VERIFY_u`**. The schedule computes `s = ceil(log2(|F|+1))`, `u = ti+s`,
and calls `VERIFY_u` (§2.2), and the selector `X3'` and Theorem 3.1'' use the
same exponent. This is exactly the requested interface. The selector proof
is unaffected, because the wrong-word event is charged to the branch's
(P-sound) clause, not to the verifier. **PASS.**

One minor precision: the pseudocode writes `q(reads)`, while the branch's
read count `N_q(B,L,u)` is a function of `u`; the prose says branches are
run at exponent `u`, so this is only a display convention, not a gap.

### 1.3 Lemma G (guard inactivity)

The two guards are `if t > n: return A^L` and `if n < L: return A^L`. Under
the promise `n >= C N*(B,L,delta)` with the theorem's `C`:

* `B > L`: by `X5(2)`, `N* >= c_B B^4 t/L >= c_B L^3 t`. Since
  `C c_B >= (4/3)G >= 4/3`, `L >= 2`, `t >= 3`,
  `n >= C N* >= (4/3)L^3 t >= max(L,t)`.
* `B = L`: by `X5(3)`, `N* >= 10^{-8} L(t+ln L)`. Since `C >= 10^8`,
  `n >= L(t+ln L) >= max(L,t)`.

So `t <= n` and `n >= L`, and `N* > 0` makes `n = 0` vacuous at the
promise. I re-checked the arithmetic on a grid in my block [D], with the
full constant `C = max{10^8, (4/3)G/c_B, 4G_=/c_=}`. **PASS.**

### 1.4 Output length

§2.4 no longer claims `|g| <= U <= n+L+1`. It says `|g|` is at most what
the accepting branch wrote, and that write is inside the branch's `O(nL)`
work bound; the default `A^L` is `O(L)`. `VERIFY_u` is also `O(nL)` by
Definition V. Hence the total work is `O(nL)` without a separate output
bound. **PASS.**

### 1.5 `h`-correct relabelling

§6.1 and §6.4 now say "`h`-correct on SPEC; verified form OPEN" for `X7'`,
`X8'`, `X9'` and `X10'`, and keep "(P-complete) on `H_6` (P17)" for `X6'`.
This is the correct distinction: `h`-correctness (the output is a rotation
of the truth w.h.p.) does not supply an `O(nL)` certificate accepted by a
fixed `VERIFY_u`. The dense branch is the only one complete on its whole
home class, and it still lacks (P-sound). **PASS.**

### 1.6 The `ln 2` bracket

The audited verifier replaces the alternating-harmonic partial sum by
`ln 2 = 2 atanh(1/3)`, with the positive tail
`z^{2m+1}/((2m+1)(1-z^2))`, `z = 1/3`. This is rigorous: all terms are
positive and the geometric tail bound is valid. The old bracket's "upper"
bound is a lower partial sum, and my block [E] confirms exactly that it lies
below an independent all-positive `ln 2 = sum 1/(j 2^j)` bracket. The new
bracket is contained in `(0.693147, 0.693148)` with width `< 10^-12`.
**PASS.**

## 2. Theorem 3.1'' and the conditional statement

### 2.1 Statement

Theorem 3.1'' assumes `X1'`, `X2'`, `X4`, `X5` items 1-4, and a finite family
`F` of promise-certified branches with home classes `H_q` covering every
`S in C_506`, `k = |F| <= 16` counting every scheduled call. It concludes
that the estimator `A` of §2 meets the target `T` with an absolute `C` that
dominates

    max{ 1, 10^8, 125 C_{0,q}, 125 c_q for every q in F,
         (4/3) G / c_B,  4 G_= / c_= }.

The note states explicitly that the conclusion is conditional on
(P-complete) on the *full* home class and (P-sound) for every branch. That
is the correct epistemic form, and the status line and Remark 3.3'' repeat
it.

### 2.2 Constants

Every term is forced by a distinct step, as in composition2:

* `125 c_q`: `N_q(B,L,u) <= c_q N*(B,L,2^-u)` and
  `N*(B,L,2^-u) <= 5^{ceil((u-t)/2)} N*(B,L,t) <= 125 N*(B,L,t)`, using
  `X2'(c)` and `u-t <= 6`;
* `125 C_{0,q}`: the same conversion for the (P-sound) threshold
  `C_0 N*(B,L,2^-u)`;
* `(4/3)G/c_B`: `X1'(3)` needs `C c_B >= (4/3)G`, since `ti <= (4/3)t`;
* `4G_=/c_=`: the `FULLREAD` gate `n >= G_= L(ti+b)`, with
  `L(ti+b) <= (4/3)L(t+b) <= (4/3)(3/c_=)N*`;
* `10^8`: Lemma G at `B = L`.

With the sample constants `c_B = 1/52500`, `c_= = 10^-8`, `G = G_= = 1`,
`C_{0,q} = c_q = 1`, the maximum is `4 x 10^8` (my block [I]). Nothing
depends on the values beyond absoluteness.

### 2.3 Proof steps

* *Scheduling.* For `B = L`, `h = L` and the `FULLREAD` gate holds; for
  `B > L`, `X1'(3)` gives `U >= B >= h`, so the gate of the regime branch
  containing `h` holds (with the independent-gate repair for
  `DENSEPREFIX`/`MONOTONELAP`). The sub-case `h = L`, `B > L` reduces to
  the `B = L` gate via `X5(1)` (or directly via `X5(4)`).
* *Read count.* `N_{q*}(B,L,u) <= c_{q*} N*(B,L,2^-u) <= 125 c_{q*} N*(B,L,t) <= n`.
* *Soundness.* For every scheduled `q`,
  `C_0 N*(B,L,2^-u) <= 125 C_0 N*(B,L,t) <= C N*(B,L,t) <= n`.
* *Error.* `(k+1) 2^-u <= 2^-t = delta`.

I found no gap in these steps. **PASS.**

### 2.4 Conditional statement

The note is honest that nothing composes today: none of `X6'`-`X10'`
has a proved (P-sound) clause on its full home class, and (P-complete) is
proved only on subclasses except for `X6'`. The status line says
"(P-complete) only on subclasses", which omits the `X6'` exception;
Remark 3.3'' states it correctly. This is a wording repair, not a
mathematical error.

## 3. The silent mis-decoding witness

The note's Remark 3.3'' claims: at `L = 3`, `B = 200`, with
`S = A^{198}C` (length 199) and `g = A^{199}C` (length 200), both primitive
with singleton 3-spectrum fibre, the score verifier of Proposition 5.4
accepts the wrong candidate `g` on truth `S`, because
`KL(q_S||q_g) < 10^-6` and the mean score gap is about `2.67 x 10^-4 < 1/8`.

I recomputed this from the read law with exact `Fraction` arithmetic and my
own rational logarithm brackets (block [F]):

* `q_S(y) = (1/199) sum_x prod_i K(S_{x+i}, y_i)`, likewise `q_g`;
* `KL(q_S||q_g) in [3.9715962e-8, 3.9715963e-8] < 10^-6`;
* `H(q_S) - H(q_g) in [2.6665e-4, 2.6665e-4]`;
* mean gap `E_{q_g} log q_g - E_{q_S} log q_g = KL + H(q_S) - H(q_g)
  in [2.6669222e-4, 2.6669223e-4] < 1/8` and `> 0`.

Both words are primitive (all rotations distinct) and their 3-mer spectra
have exactly one Eulerian rotation class (exhaustive enumeration of the
order-2 de Bruijn multigraph). The mechanism then is sound: the test
`|T - E_{q_g}s_g| <= 1/8` has `T -> E_{q_S}s_g`, at distance
`2.67 x 10^-4` from the threshold centre, so it accepts `g` with probability
tending to one. This is a concrete failure of the candidate verifier, and
the note correctly does not claim that any present branch emits `g`.
**PASS.**

## 4. Does the theorem need cross-length `(US)`?

### 4.1 Only `X5` items 1-4 are used

Inspecting Theorem 3.1'':

* Lemma G uses `X5(2)` (for `B > L`) and `X5(3)` (for `B = L`);
* the `FULLREAD` gate uses `X5(4)` (hence `X5(3)`), and in the `h = L`,
  `B > L` sub-case `X5(1)`;
* `X1'(3)` uses `X5(2)`.

No step uses `N*(B,L,delta) <= C B^4 t/L` (`X5` item 5), and no step compares
two read laws. Proposition 5.1'' is correct. The nstar8 audit independently
confirms this (its composition part (a), PASS, with repair R5 that
`X5(1)` and `X5(4)` are also used). **PASS.**

### 4.2 `(US)` does not give `X5(5)`

The note's argument is right in substance: `X5(5)` is a sup over all
truths `|S| <= B`, and a per-pair bound `KL >= cL/B^4` controls one pair at
`n ~ B^4 t/(cL)` reads; a union bound over the truths costs an exponent.
But the displayed arithmetic is off by a factor two. There are about
`4^B` DNA words, so `log2(4^B) = 2B`, not `B`: the required exponent is
`t + 2B`, at `n ~ (t + 2B) B^4/L`. My block [H] checks `4^B = 2^{2B}`,
that `4^B 2^{-(t+2B)} = 2^{-t}` closes the union, and that
`4^B 2^{-(t+B)} = 2^{B-t} > 2^{-t}` does not. The conclusion is unchanged
and in fact stronger. **PASS with the stated numerical repair.**

## 5. Status table and labels at `af0df30`

The audited note is based on `origin/optimal-noisy` at `5616033`. The tip
`af0df30` adds exactly the nstar8 note, its audit, the `B=L` dispatch note
and its audit (six commits including the two pointer commits). The note's
labels are therefore stale in two rows and in §0.2.

### 5.1 nstar8

[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) is now
audited in [nstar8-audit-506.md](nstar8-audit-506.md) at `d7b5f6e` (integrated
on `optimal-noisy`): **no claim is a FAIL**; repairs R1-R5. Lemma A passes
with R1 (the "exactly one multiplicity-1 segment" clause is false;
`001` at `L=2` is the counterexample), Theorem 2 and Theorem 3 pass,
Theorem 4 passes with R2/R3 and stays conditional on the spread hypothesis,
and the composition claim passes with R4 ("equivalent" overstates the
length-first remark). The uniform cross-length `(US)` remains **OPEN**.
The note's row should read "**AUDITED** (no FAIL; repairs R1-R5; uniform
`(US)` still OPEN)" instead of "UNAUDITED". Since the audited note does not
rely on it, only the label changes.

### 5.2 The `B=L` dispatch

[full-read-dispatch-506.md](full-read-dispatch-506.md) is now audited in
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md) at
`6ff8e42` (integrated on `optimal-noisy`): Theorem A passes with a proof
repair, Theorem C and its exponent pass, and the coverage of
`R1 union {L >= 100, (H)}` passes modulo the work-guard caveat and the
`L < 100` qualification. The audit's FAILs are confined to finite-instance
straddle/routing counts (evaluated at `k_s=9` instead of `k_a`) and to the
near-periodic summary; the alignment branch is promise-correct on `(H)` but
its (P-sound) is **not established** and it returns no certificate, so the
dispatch **does not discharge `X10'`**. The note's `X10'` row should keep
"verified form OPEN", with the dagger explaining this, and the §6.2 dispatch
row should read "**AUDITED** (PASS with repairs; does not discharge
`X10'`)".

### 5.3 Same-length yardstick row

The row "same-length `(US)`: `KL >= 8 lambda^4 L/B^4` for every `k*`" is not
what nstar6 proves. Its theorem is
`KL >= (1/2)(4 lambda^2)^m/h^2`: for `m >= 2` (equal composition,
`k* >= 2`) this is `>= 8 lambda^4/h^2 >= 8 lambda^4 L/B^4`, but for `m = 1`
(`k* = 1`) it is only `2 lambda^2/h^2`. The nstar6 audit §8 records exactly
this qualification. The `k* = 1` bound still proves same-length `(US)` with
`c = 2 lambda^2`, since `2 lambda^2/h^2 >= 2 lambda^2 L/B^4` (my block [G]);
so the uniform constant over all `k*` is `2 lambda^2`, not `8 lambda^4`,
unless the `k* = 1` case is strengthened separately. The row should be
split. The statement `8 lambda^4 L/B^4` itself is not refuted: at
`(h,L,B) = (3,3,3)` the primitive pair `AAC`/`ACG` has exact
`KL in [3.6157, 3.6158]`, far above the claimed `0.2248`; it is just not
proved by the cited source.

### 5.4 nstar7 Theorem 2

The note lists the repairs "equal 2-window laws, `L >= 3`, `a | c1(S)`,
`b | c1(T)`". The nstar7 audit also requires the boundary `c1(S) = a` to be
excluded separately (the proof does it by the gap sum). This is a minor
completeness repair.

### 5.5 Source pin

§0.2 and the status line pin the context to `5616033`. For an audit at
`af0df30` the pin should be updated; the only intervening #506 changes are
the four nstar8/dispatch files (plus pointers), so no other status moves.
**Verdict for the status table: item 11 FAIL as written (stale nstar8 and
dispatch labels); items 12 and 5.4 PASS with the repairs above; all other
rows PASS.**

## 6. Smallest open set and its order

§7.1 says the set is `{X6', X7', X8', X9', X10'}`, sufficient by
Theorem 3.1'' because the five home classes partition `{h >= L}`, and
"minimal for the architecture" because each regime needs a covering branch
and no proved branch covers two. The caveat that a single branch spanning
adjacent regimes would shrink the set is correct; the minimality is relative
to the present architecture, not an absolute lower bound. The note also
correctly refuses to call the decomposition
`{P-sound self-check} union {P-complete on R0..R4}` a proven decomposition:
a generic self-check still needs per-regime acceptance proofs, so the honest
count is five obligations with two halves each.

The recommended order in §7.2 is: interface (done), shared (P-sound),
`X10'`, `X8'`, `X7'`, `X9'`, `X6'`. This is the order of
`composition2-audit-506.md` §6 with the interface repairs already applied:
the shared self-check is the highest-leverage statement, `X10'`/`X8'` have
audited `O(nL)` positives, `X7'` has no correct general branch, and `X6'`'s
(P-sound) falls out of a generic self-check if one exists. The placements
are a heuristic, as the note says; the width table is exact
(`L=30`: `5, 31, 219340`; `L=100`: `19, 1303, 21867594310228968`, checked in
my block [A]) and the proxy counts lengths, not truths or hardness.
**PASS with qualifications.**

## 7. The audited finite verifier

I ran `verify_506_composition3.py` read-only:
`OK: 17985 composition3 checks passed` (0.45 s). Its blocks [A]-[N] match
the list in the audited note's §8. I re-derived the load-bearing ones:

* [C] now checks the exact integer fact `ti >= t` instead of the
  composition2 tautology, and the union bound and majority arithmetic;
* [D] checks the guard inequalities; its displayed `C` omits the
  `4G_=/c_=` term, but the guard lemma only needs `10^8`, so the omission
  does not weaken the check;
* [K] is the silent witness above; my independent computation reproduces
  the brackets and the two inequalities;
* [N] validates the repaired `ln 2` bracket against the old one; my
  block [E] does the same comparison with an independent series;
* [F]'s `2^{L-1} >= K4` for `11 <= L < 80` is finite evidence only; the
  all-`L` refutation of Definition 3.1 in the dense regime is the analytic
  growth comparison in the certified audit, as the note says.

No block asserts a false finite claim as far as I can check; the unverified
statements are the analytical ones, which the script does not claim to
check. **PASS.**

## 8. Corrected statements (summary)

1. **Status labels (`af0df30`).** nstar8: AUDITED (no FAIL; repairs R1-R5;
   uniform `(US)` OPEN). `B=L` dispatch: AUDITED (PASS with repairs; covers
   `R1 union {L >= 100, (H)}` modulo guards; does not discharge `X10'`).
2. **Same-length `(US)`.** `8 lambda^4 L/B^4` is proved for `k* >= 2`;
   `k* = 1` gives `2 lambda^2/h^2`, hence `(US)` with `c = 2 lambda^2`.
   The uniform constant over all `k*` is `2 lambda^2` from nstar6 alone.
3. **Union bound.** With `4^B` truths the exponent cost is `2B`, so the
   scale is `(t + 2B) B^4/L`, not `(t + B) B^4/L`.
4. **Source pin.** `5616033` -> `af0df30`; the only intervening #506 files
   are nstar8/dispatch and their audits.
5. **nstar7 Theorem 2.** Add the boundary exclusion `c1(S) = a`.
6. **Status line.** "(P-complete) only on subclasses" should except `X6'`,
   which is complete on `H_6`.

## 9. Finite verifier of this audit

`python3 docs/research/verify_506_composition3_audit.py` checks, with exact
integer/rational arithmetic and independent code:

* [A] `K`, `K4`, their ordering, `K >= 6L/5`, the regime partition on every
  boundary, and the §7.2 widths for `L = 2..200`, plus `L=30`/`L=100`;
* [B] `X1'(1)` on a grid, the `ti`/`t` counterexample
  (`L=2, B=3, t=31/10, n=126`, `U_ti=2<B`, `U_t=3`), and `ti <= 4t/3`;
* [C] the exact `2^-ti <= 2^-t` comparison, the `k+1` union bound for
  `k <= 16`, `(t+6)/t <= 3`, and the majority bound;
* [D] the guard inequalities with the full constant
  `C = max{10^8, (4/3)G/c_B, 4G_=/c_=}`;
* [E] the old `ln 2` bracket is below an independent all-positive bracket,
  and the new `atanh(1/3)` bracket contains it and has width `< 10^-12`;
* [F] the silent witness: primitivity, singleton 3-spectrum fibre, exact
  `KL` and entropy brackets, `KL < 10^-6`, mean gap in
  `[2.6669e-4, 2.6669e-4] < 1/8`;
* [G] the same-length `k* = 1` constant: `2 lambda^2/h^2 < 8 lambda^4 L/B^4`
  at `h=L=B=3`, the proved `2 lambda^2` `(US)` comparison on a grid, and
  the exact `KL(AAC||ACG)` above the claimed constant;
* [H] `4^B = 2^{2B}`; the union closes at `t+2B` and fails at `t+B`;
* [I] the constant bookkeeping of Theorem 3.1'' (sample `C = 4 x 10^8`).

Recorded output 2026-12-11:

```
[A] thresholds, ordering and regime partition
[B] dispatch at an integer exponent, and the 4/3 repair
[C] confidence conversion, union bound, stability factor
[D] Lemma G guard-inactivity arithmetic
[E] ln 2 bracket repair
[F] silent-mis-decode witness A^198 C / A^199 C at L = 3, B = 200
    KL in [3.972e-08, 3.972e-08]
    mean gap in [2.667e-04, 2.667e-04]
[G] same-length k* = 1: nstar6 gives 2 lambda^2/h^2, not 8 lambda^4 L/B^4
    KL(AAC||ACG) in [3.6158, 3.6158]
[H] the 4^B union bound costs 2B in the exponent, not B
[I] Theorem 3.1'' constant bookkeeping
    sample C = 400000000 = 4.000e+08
OK: 9728 composition3-audit checks passed
```

The computations are evidence for the finite instances only; the unbounded
statements are the arguments in §§1-5.

## 10. Ledger

**Question.** Independent audit of the repaired promise composition note:
whether every repair of `composition2-audit-506.md` §8 is applied correctly
(sparse-call removal, `VERIFY_u` at exponent `u`, Lemma G, output length,
`h`-correct relabelling, `ln 2` bracket), whether Theorem 3.1'' and its
conditional statement are correct, whether the silent mis-decoding witness
`A^198 C`/`A^199 C` at `L = 3` has the claimed `KL` and mean gap, whether
the theorem needs cross-length `(US)` and which `X5` items it uses, whether
`(US)` could give `X5(5)`, and whether the status table and the smallest
open set are correct at the current tip.

**Result.** The theorem and all six interface repairs pass. Definition V
defines the verifier at the branch exponent and assumes no soundness of it;
Lemma G proves both guards inactive with `C >= 10^8`; output length is
charged to branch work; the subclass positives are relabelled
`h`-correct with the verified form OPEN; and the `ln 2` bracket is rigorous.
Theorem 3.1'' is a valid conditional implication with an absolute constant,
and it uses only `X5` items 1-4, never cross-length `(US)`. The silent
witness recomputes: `KL in [3.9716e-8, 3.9716e-8]`, mean gap
`2.6669e-4 < 1/8`, both
words primitive with singleton 3-spectrum fibre, so the score test accepts
the wrong candidate. The remaining defects are status-level: the nstar8 and
dispatch rows are stale (both now audited; the dispatch still does not
discharge `X10'`), and the same-length `(US)` row needs the `k* = 1` case
split (`2 lambda^2`, not `8 lambda^4`). The union-bound remark should read
`2B` instead of `B`. The smallest open set is the five branch obligations,
with the shared (P-sound) half first, then `X10'`/`X8'`, `X7'`, `X9'`,
`X6'`.

**Epistemic class.** Independent audit of an analytical composition note:
proof re-derivation, exact finite arithmetic, and source/status
reconciliation. No Lean, no new estimator, no lower bound, no milestone.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented reads; `t >= 3`; `N*` with a
comparator that knows `B` but not `h`; the audited sources at their
corrected statements; Definition P with Definition V as the interface.

**Evidence.** `composition3-promise-506.md` and
`verify_506_composition3.py` at `11c86b7`; on `origin/optimal-noisy` at
`af0df30`: `composition2-promise-506.md`, `composition2-audit-506.md`,
`middle-band-certified-audit-506.md`, the nstar6/nstar7/nstar8 notes and
audits, and `full-read-dispatch-506.md` with its audit; and
`verify_506_composition3_audit.py`.

**Failed approaches.** Treating nstar8 or the `B=L` dispatch as unaudited at
the current tip (both audits are integrated). Reading nstar6 as giving
`8 lambda^4 L/B^4` at `k* = 1` (it gives `2 lambda^2/h^2`). Counting a
`4^B` union bound as a factor `B` in the exponent (it is `2B`). Treating
`h`-correctness as (P-complete) without a fixed verifier. Scheduling calls
with no obligation. Using `X5(5)` or a pair-separation statement in the
composition (it uses neither).

**Recommended next packet.** Attack the shared (P-sound) obligation: an
`O(nL)` certificate self-check with a proved `B`-scaled separation lemma
(spectrum-count goodness-of-fit at the candidate length, or a two-sided
comparison with a computable reference law), disposing of `(O3)` and
`|g| <= B`. In parallel, `X10'`/`X8'` have audited `O(nL)` positives and
need the self-check; `X7'` needs a correct general branch before any
certificate.

**Branch and commit.** `research/506-s49-c3audit-20261211`; this note and
`verify_506_composition3_audit.py` are committed on that branch. The
audited branch `research/506-s49-compose3-20261211` at `11c86b7` was not
edited.
