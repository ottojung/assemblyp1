# Independent audit of `x10-o4-hguard-506.md`: the guarded pair decoder `PAIR300G_u` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R1-R2, applied to the
audited note on this branch; not Lean-checked; no milestone completion; no
general lower bound.** Session 50, 2026-12-15, branch
`research/506-s50-o4hguardaudit-20261215`, based on
`origin/research/506-s50-o4hguard-20261215` (`4cb75760`) with
`origin/optimal-noisy` merged first (already an ancestor). I did not write
the audited note and I did not reuse its verifier code. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.

Audited note: [x10-o4-hguard-506.md](x10-o4-hguard-506.md), author verifier
`verify_506_x10_o4_hguard.py` (45 recorded checks, all passing on this
branch).

Companion finite verifier of this audit:
[`verify_506_x10_o4_hguard_audit.py`](verify_506_x10_o4_hguard_audit.py)
(written from the definitions, sharing no code with the author's verifier;
standard library and `fractions.Fraction`; exact integer and rational
arithmetic; rigorous rational `ln` bounds by the `atanh` series with exact
tails; no randomness; no floating point in any decision).

Labels as in the audited note: **proved**, **imported audited**,
**verified finite** (exact bounded computation; evidence only), **repair**,
**open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Every import used at its audited scope: `Psi_long` hypotheses, exponent and sample size; the existential use of the guard; the guard and `PAIR300` see the same reads; `PAIR300`, `N*`, shift and `ln 2` | **PASS** |
| 2 | Theorem GC: the `u+3` budget split, the sample size, `N_q^G <= 10^18 N*` recomputed with the audited `N*` lower bound | **PASS** |
| 3 | Theorem GS: soundness for every truth with `h >= L` (not only `h = L`), the subset steps M1/M2, the general-`delta` conversion and the constants `2^205`/`2^210` | **PASS** |
| 4 | The `h = L+1` population example and the general-`h` mean laws, recomputed exactly | **PASS with repair R1** |
| 5 | Worst-case `O(nL)` for the combined branch on every input; the estimator uses neither `h` nor `B` | **PASS** |
| 6 | Scope: O4 stays OPEN, nothing upgraded beyond what is proved | **PASS with repair R2** |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (applied on this review branch); every packet item passes after the repairs.>>

## 1. Method and scope

I read the audited note in full, the goal scope lock
([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)),
Definition P and Definition V in
[composition3-promise-506.md](composition3-promise-506.md) §3.2 (with
§1.1-1.3, `X2'` and `X5`), the O4 entry and the O4 section of
[m2-gap-map-506.md](m2-gap-map-506.md), the O4 statement of
[m2-plan-506.md](m2-plan-506.md), and the source notes and audits of every
import: [x10-o4-nonloc-506.md](x10-o4-nonloc-506.md) with
[x10-o4-nonloc-review-506.md](x10-o4-nonloc-review-506.md),
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) with
[full-read-bl-guard-long-audit-506.md](full-read-bl-guard-long-audit-506.md),
and [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
with [full-read-bl-guard-repair-audit-506.md](full-read-bl-guard-repair-audit-506.md).

Then I recomputed every exact and finite claim from the definitions with my
own code ([`verify_506_x10_o4_hguard_audit.py`](verify_506_x10_o4_hguard_audit.py)):
the combination constants and the error-budget split; the gate arithmetic
against both imported gates and against `N*`, with rigorous rational lower
bounds on `ln L` (so the `10^18` comparison is checked on a grid with the
real logarithm, not only its symbolic reduction); the general-`h` mean laws
by exact start/read-position enumeration at six toys; the `h = L+1`
example exactly, including a small-`h` analogue of the whole population
classification; the general-`delta` conversion; the exact `PAIR300` work
count; the M1/M2 predicate logic; and the import-scope text of the source
notes. I also read the proofs line by line and tried to break the gate
comparison, the `h = L`/`h > L` split and the general-`delta` conversion.

Taken as imported at their audited scopes (not re-proved here):
Definition P/V, `N*` and `X5` items 1-4, `X2'(c)`, the `PAIR300` theorems,
and `Psi_long`'s theorems, each with the audit record cited below.

## 2. Item 1: imports at their audited scopes (PASS)

### 2.1 `PAIR300`

* (I-PAIR-C) is Theorem C of [x10-o4-nonloc-506.md](x10-o4-nonloc-506.md):
  for `S in H_300(L)`, `L >= 2000`, `u' >= 3` and
  `n >= 1000 L(u'+2)`, the branch returns its verified rotation with
  probability `>= 1 - 2^-u'`, and `N_q <= 10^11 N*` for every `B >= L`.
  The independent audit
  [x10-o4-nonloc-review-506.md](x10-o4-nonloc-review-506.md) §0 records
  **PASS with repair R1** (`n = 0` guard). The repair only makes the
  branch total on the empty input; it does not change the theorem, the
  gate or the constant.
* (I-PAIR-S) is Theorem Snd there: at `B = L`, for every primitive
  length-`L` truth, `n >= 10^11 N*(L,L,2^-u')` gives wrong verified output
  with probability `<= 2^-u'`. The same audit passes it (§4).
* (I-PAIR-RT): worst case `1210 nL` for `n >= 1`, `O(1)` at `n = 0` or
  `L < 2000`; the audit §2 recounts `n(1204L-180600)+604+L <= 1206 nL`.

The use here is at `u' = u+3`: `u' >= 6 >= 3` in Theorems GC and GS, and
the source gates are dominated (Section 3 below). No slice statement is
used at `B > L`: in Theorem GS the `h = L` case uses (I-PAIR-S) only at
`B = L` (via `N*(L,L) <= N*(B,L)`), and the `h > L` case does not use
`PAIR300` soundness at all.

### 2.2 `Psi_long`

`Psi_long` is the test of
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) §3: for
`L >= 18` it is the repaired `Psi_U'` of
[full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md), plus
`(UM)`/`(BND)` conjuncts for `L <= 17`.

* (I-GUARD-C) is Theorem COMP there: if `|S| = L`, `g` is a rotation of
  `S` and `n >= 2^29 L(v + ln L)`, then `Pr[Psi_long_v accepts g] >= 1 -
  2^-v`. This is exactly the statement imported, at exponent `v = u+3` and
  at the sample size `N_q^G >= 2^29 L(v + ln L)`.
* (I-GUARD-S) is Corollary SG-ALL there: Theorem SG-LONG for `h >= 2L`
  joined with Theorem SG-2L of the repair note for `L < h < 2L`, giving
  `Pr[exists length-L g : Psi_long_v accepts g] <= 2^-v` at
  `n >= 2^200 N*(B,L,2^-v)` for every `S in C_506`, `|S| <= B`, `h > L`,
  and the same conclusion at `n >= 2^205 N*(B,L,delta)` for general
  `0 < delta <= 1/8`. Theorem SG-2L is stated at exactly these constants in
  the repair note, and its acceptance transfers from `Psi_U'` to
  `Psi_long` because `Psi_long` contains every conjunct of `Psi_U'`
  (`L >= 18`: equal tests; `L <= 17`: `(UM)` and `(BND)` added).
* (I-GUARD-RT) is the runtime paragraph of §3: deterministic, using
  neither `h` nor `B`, worst-case `O(nL)` word-RAM for `n >= 1` including
  preprocessing and output.

The source audits are PASS: the guard-long audit records **PASS with
repairs R-1, R-2, R-3 and verifier items V-1, V-2, no FAIL**, and states
explicitly that no repair changes a theorem, exponent, constant, class or
open/proved label (R-1 is a local range-bound slip, R-2 a downstream
wording, R-3 a completeness exponent cited above its audited value; the
allocation still closes). The repair note is also **PASS with repairs
R-1-R-8**; its SG-2L repairs R-4/R-5/R-7/R-8 leave the theorem's constants
`(2^29, 2^200)`/`2^205` and its conclusion unchanged (the audit §5
re-derives them).

The gap map's E20 entry, "X10' guard half for |S|>L (Psi_long)", is
labelled PROVED-AUDITED at exactly these statements. E21 refutes the
`Psi_U` guard route, a different test (`Psi_long` repairs the `(V)` input
that refutation used); there is no conflict.

### 2.3 Same reads, not an independent split

The guard is run on the same reads as `PAIR300` (no sample split). This is
harmless for both uses:

* Soundness, `h > L`: (M2) contains the guarded-output event in
  `E_guard = {exists length-L g : Psi_long accepts g}`, an event on the
  reads alone; (I-GUARD-S) bounds its probability, and no independence
  between the two stages is needed.
* Completeness, `h = L`: the union bound charges
  `Pr[PAIR300 fails] + Pr[Psi_long rejects g_S]`. `g_S` is a fixed word
  determined by `S` (unique `T` at position `0`), so the second term is
  exactly the (I-GUARD-C) failure probability for that fixed word; it does
  not matter that the branch reaches the guard only on the (correlated)
  `PAIR300` success event, because
  `Pr[success and guard rejects g_S] <= Pr[guard rejects g_S]`.
* Soundness, `h = L`: the guard is not used; (M1) reduces to the slice
  theorem.

An independent split would also be admissible but is not needed; the note
does not claim one.

### 2.4 `N*`, the shift and `ln 2`

(I-PV) uses `X5(1)` (monotonicity in `B`) and `X5(3)`
(`10^-8 L(t+ln L) <= N*(L,L,delta)`), both PROVED and audited in
composition3. (I-SHIFT) is `X2'(c)`, PROVED: for `s' = 3`,
`5^{ceil(3/2)} = 25`. The general-`delta` form at `u_delta =
ceil(log2(1/delta))+2` uses `s' = u_delta - log2(1/delta) in [2,3]`, hence
`5^{ceil(s'/2)} <= 25` (at `s' = 2` it is `5`, even better). (I-LN2),
`2/3 < ln 2 < 7/10`, is re-derived in the audited `PAIR300` note; my
verifier re-derives a rigorous bracket inside the same interval and uses
it for the `ln L` bounds.

## 3. Item 2: Theorem GC (PASS)

The `u+3` split. `PAIR300` at exponent `u+3` and `Psi_long` at exponent
`u+3` are both invoked, so the two failure probabilities are each
`2^{-(u+3)}`; the union is `2^{-(u+3)} + 2^{-(u+3)} = 2^{-(u+2)} <= 2^-u`
(the last step for `u >= 2`; the note only needs `u >= 3`). This is the
allocation identity, checked exactly on a grid.

The sample size. `N_q^G(L,u) = 2^29 L(u+3+ceil(log2 L))`.

* Against the `PAIR300` gate at `u' = u+3`: `ceil(log2 L) >= 11` for
  `L >= 2000` (since `2^10 = 1024 < 2000`), so
  `u+3+ceil(log2 L) >= u+5` and `2^29 >= 1000` gives
  `N_q^G >= 1000 L(u+5)`.
* Against the guard completeness gate: `ln L <= log2 L <= ceil(log2 L)`
  (using `ln 2 < 1`), so `N_q^G >= 2^29 L(u+3+ln L)`.

The `10^18` comparison, recomputed with the audited lower bound. By
`X5(3)`, `N*(B,L,2^-u) >= N*(L,L,2^-u) >= 10^-8 L(u+ln L)`. Also
`ceil(log2 L) <= log2 L + 1 <= (3/2) ln L + 1` (using `ln 2 >= 2/3`), so

```
N_q^G <= 2^29 L (u + 4 + (3/2) ln L) <= 3 * 2^29 L (u + ln L)
      <= 3 * 2^29 * 10^8 N*(B,L,2^-u),
```

where the middle step is `4 <= 2u + (3/2) ln L` (true for `u >= 3`), and
`3 * 2^29 * 10^8 = 161061273600000000 <= 10^18` exactly. My verifier
checks the final inequality on a grid `L = 2000..2^20+3`, `u = 3,4,5,10,100`
with rigorous rational lower bounds on the actual `ln L`, not only the
symbolic reduction. The comparison is uniform in `B >= L` because the
right side is monotone in `B`.

The proof of Theorem GC itself: on the `PAIR300` success event the
candidate is the fixed `g_S`; the guard's completeness for `g_S` and the
`PAIR300` completeness are unioned as above; the branch verifier accepts
`g_S` because both stages accept. Correct.

## 4. Item 3: Theorem GS (PASS)

The statement is Definition P's (P-sound) at `C_0 = 2^205` for all
`L >= 2`, `B >= L`, `u >= 3` and `S in C_506`, `|S| <= B`.

* `h = L` (M1 + slice). Guarded output implies unguarded `PAIR300` output
  of the same `g` (the guard only filters step-1 candidates), and a
  `VERIFY^{PG}`-accepted certificate implies the branch-local `PAIR300`
  verifier accepts: the composite verifier checks that the recomputed
  candidate is `g`, the letter test and the singleton present sets, which
  are exactly `PAIR300`'s acceptance conditions with `g` the step-5 word.
  Then
  `n >= 2^205 N*(B,L,2^-u) >= 2^205 N*(L,L,2^-u) >= (2^205/25)
  N*(L,L,2^{-(u+3)}) >= 10^11 N*(L,L,2^{-(u+3)})`, because `25 <= 2^5`
  and `25 * 10^11 <= 2^205`; (I-PAIR-S) at `u+3` gives `2^{-(u+3)}`.
* `h > L` (M2 + guard). A guarded output `g` has `|g| = L < h`, so it is
  automatically not a rotation, and it lies in `E_guard`. Since
  `25 <= 2^5`, `2^205/25 >= 2^200`, so `n >= 2^200 N*(B,L,2^{-(u+3)})`
  and (I-GUARD-S) at `v = u+3` bounds `Pr[E_guard] <= 2^{-(u+3)}`.

All `h >= L` are covered: `h = L`, `L < h < 2L` (SG-2L) and `h >= 2L`
(SG-LONG), with no gap or double count at `h = 2L`. The `L < 2000` case
abstains at step 0. The general-`delta` conversion (Corollary GS-delta):
`u_delta = ceil(log2(1/delta)) + 2 >= 5`, `N*(B,L,2^-u_delta) <= 25
N*(B,L,delta)`, `25 * 2^205 <= 2^210`, and
`2^{-u_delta} = (1/4) 2^{-ceil(log2(1/delta))} <= delta/4 <= delta`. The
constants `2^205`/`2^210` are exactly the imported ones plus the shift
factors checked above. No step fails; there is no counterexample.

## 5. Item 4: general-`h` mean laws and the `h = L+1` example (PASS with repair R1)

**Lemma 2.1.** For a circular `S` of length `h >= L` and `1 <= d < L`,
each position `p` occurs in exactly `L` letter pairs `(x,i)` and exactly
`L-d` pair positions, so averaging the channel gives

```
E[X_a] = alpha + beta m_a/h,
E[Z_d^{a,c}] = (1/h)[alpha^2 h + alpha beta (m_a+m_c) + beta^2 N_d].
```

The proof is correct (denominators `h`, indices mod `h`), and my verifier
confirms both displays by exact start/read-position enumeration at six
toys, including `h = L+1`, `h = 2L-2` and `h = L`. This is a population
mean law only; the note correctly asserts no variance bound for `h > L`
(the conditional letter mean is no longer constant).

**The example.** `S'` has length `L+1`, `m_T = m_C = m_G = 1`,
`m_A = L-2`, gaps `100` and `200`, and is primitive (unique `T`). Exact
recomputations at `L = 400, 2000, 2001, 2048, 4096, 10007`:

* singleton letter margin `|E[X_a]-mu_a^*| = beta/(L(L+1))`;
* `A` margin `3 beta/(L(L+1))`;
* present-lag excess
  `beta[(beta+2 alpha)/(L+1) - (beta/2+2 alpha)/L]
  = beta(14L-15)/(30L(L+1)) > 0`;
* absent-lag margin
  `2 alpha beta(1/(L+1)-1/L) - beta^2/(2L) < 0`.

So the population classification indeed marks exactly the two directed gaps present and would rebuild the length-`L` gap word, which is not a
rotation of `S'`.

**Repair R1 (letter margin).** The note concluded the letter test passes
from the bound `< 2 tau_L`, but the test uses tolerance `tau_L`; `2 tau_L`
is not enough. The exact margins are below `tau_L` for `L >= 6`, so the
claim is true with the correct bound. I replaced the three occurrences
(Section 0, Section 2, Section 10) by `tau_L` (with `2 tau_L` as the weak
consequence) and fixed the sign: the singleton difference is
`|E[X_a] - mu_a^*|`, since `E[X_a] - mu_a^* = -beta/(L(L+1))`.

The example remains a population statement about the `604` means, as the
note says: it does not lower-bound any estimator, and the note makes no
claim that `S'` lies in `C_506` or that `PAIR300` outputs that word with
high probability. That is the honest scope and I confirm it.

## 6. Item 5: worst-case `O(nL)` and length blindness (PASS)

* Work. For `L >= 2000`, `n >= 1`: `PAIR300` costs
  `n(1204L-180600)+604+L <= 1210 nL` (I re-derived the count: `4nL`
  letters, `4n(300L-45150)` pair inspections, `604` comparisons and `L`
  output letters, and checked the inequality exactly at
  `L = 2000,2001,2048,4096,10^6` and `n = 1,2,5,100`). The guard is run
  at most once, on one candidate, and is `O(nL)` by (I-GUARD-RT); its
  conjuncts are one pass of counts and moments, `O(L^2) <= O(nL)` for the
  `(BND)` preprocessing above its gate (`n >= 10^7 L` there), `O(L^{3/2})`
  primitivity, and the `L <= 17` bounded-`L` test. The verifier recomputes
  both stages once. At `n = 0` or `L < 2000` the branch abstains in
  `O(1)`, within `O(nL + L)`.
* Length blindness. The branch consults `n`, `L`, `u` and the reads.
  `PAIR300` uses `n, L` and the reads; `Psi_long` is audited to use
  neither `h` nor `B`; `u+3` is a function of the design exponent. `h` and
  `B` appear nowhere in Definition 3.1, and my verifier's reference
  procedures have no `h`/`B` argument.

## 7. Item 6: scope (PASS with repair R2)

The note's status, Section 0, Section 8 and ledger all keep O4 **OPEN**
and limit the result to the branch's own Definition P clauses on
`H_300`; the class is unchanged (gaps at most `300`, three singleton
markers, `A` background, `L >= 2000`), the selector registration is
explicitly not claimed, and no lower bound or milestone completion is
asserted. The gap-map paragraph keeps the O4 label OPEN.

**Repair R2 (scope wording).** Section 6 said the composition
"discharges exactly the two items Section 6.2 of the PAIR300 note left
open" - but Section 6.2 left open (a) full `(P-sound)` for `B > L` and
(b) selector discharge, and only (a) is discharged here (Section 8 says
so). I replaced it by "the `(P-sound)` item ..., and nothing else: the
selector registration ... remains open". The mathematical content is
unchanged; the wording now agrees with Section 8 and the gap map.

The branch verifier `VERIFY^{PG}_u` is branch-local: Definition V's shared
`VERIFY_u` registration is exactly the open selector bookkeeping, and the
note does not claim it.

## 8. Repairs applied

* **R1.** Section 0, Section 2 and Section 10 of
  [x10-o4-hguard-506.md](x10-o4-hguard-506.md): the `h = L+1` example's
  letter margins are bounded by `tau_L` (they are `< tau_L` for `L >= 6`),
  not only by `2 tau_L`; the singleton difference is written as an
  absolute value. Reason: the letter test's tolerance is `tau_L`.
* **R2.** Section 6 of the same note: the composition discharges the
  `(P-sound)` item of the `PAIR300` note's Section 6.2, not both items;
  selector registration remains open. Reason: agreement with Section 8
  and the gap map.

Neither repair changes a theorem, an exponent, a constant, a class or an
open/proved label.

## 9. Finite verifier

`python3 docs/research/verify_506_x10_o4_hguard_audit.py` (standard
library and `fractions.Fraction`; exact arithmetic; rigorous rational
`ln` bounds; no randomness). It checks:

* **[A]** a rigorous `ln 2` bracket inside `(2/3,7/10)`; `5^2 = 25`;
  `25*10^11 <= 2^205`, `25*2^200 <= 2^205`, `25*2^205 <= 2^210`;
  `3*2^29*10^8 = 161061273600000000 <= 10^18`; the budget identity
  `2^{-(u+3)}+2^{-(u+3)} = 2^{-(u+2)} <= 2^-u` on a grid.
* **[B]** on `L = 2000..2^20+3` (15 values): exact `ceil(log2 L)`,
  `N_q^G >= 1000 L(u+5)`, `N_q^G >= 2^29 L(u+3+ln L)` and
  `N_q^G <= 10^18 * 10^-8 L(u+ln L)` for `u = 3,4,5,10,100`, using
  rigorous lower bounds on the actual `ln L`.
* **[C]** the mean laws by exact start/read-position enumeration at six
  toys with `h = L`, `h = L+1`, `h = 2L-2` and `h = 9, L = 4`.
* **[D]** the `h = L+1` example exactly at six lengths (letter margins,
  present excess, absent margin), and a small-`h` analogue (`L = 7`,
  `h = 8`) where the whole population classification is computed: the
  letter test passes and the present sets are `{1}` and `{2}`.
* **[E]** for seven `delta`: `u_delta >= 5`, `2^-u_delta <= delta`, and
  the shift exponent `s' in [2,3]` so the factor is at most `25`.
* **[F]** the exact `PAIR300` count `n(1204L-180600)+604+L <= 1210 nL`.
* **[G]** the M1/M2 predicate inclusion on all toy verifier assignments.
* **[H]** the import-scope constants appear literally in their source
  notes (`1000 L (u+2)`, `10^11`, `1210 nL`; `2^29 L(u + ln L)`,
  `2^200 N*(B,L,2^-u)`, `2^205 N*(B,L,delta)`; `5^{ceil(s'/2)}`,
  B-monotonicity, `10^{-8} L(t+ln L)`).
* **[I]** note and gap-map status: the note keeps O4 OPEN and the gap-map
  O4 entry cites the note, this audit and an AUDIT-STATUS quote.

## 10. Honesty

**Proved here (this audit):** no new mathematical theorem; the audit
re-derives the note's lemmas and their import scopes and finds two textual
repairs (R1, R2).

**Verified finite (exact, bounded; evidence only):** the blocks [A]-[G]
of the companion verifier.

**Imported audited:** Definition P/V, `X5` items 1-4, `X2'(c)`, the
`PAIR300` theorems (audit PASS with R1), `Psi_long`'s Theorem COMP and
Corollary SG-ALL (guard-long audit PASS with R-1..R-3, V-1..V-2) with
Theorem SG-2L (repair audit PASS with R-4/R-5/R-7/R-8).

**Open:** gaps beyond `300`, more markers, non-`A` background,
`U \ SING`, `L < 2000` decoding, the selector registration of
`VERIFY^{PG}_u`, and the rest of `U \ E_16`. Not Lean-checked.

## Ledger

- **Question.** For packet #506 milestone 2 (exactly `eps = 1/20`), gap-map
  leaf O4, is `x10-o4-hguard-506.md` correct: does every import stay at
  its audited scope (`Psi_long`'s hypotheses, exponent, sample size; the
  existential guard use; same reads vs split; `PAIR300`, `N*`, shift,
  `ln 2`); is Theorem GC's `u+3` split and `N_q^G <= 10^18 N*` right; is
  Theorem GS sound for every `h >= L` with correct M1/M2 subset steps,
  general-`delta` conversion and `2^205`/`2^210`; are the `h = L+1`
  example and the general-`h` mean laws exact; is the combined worst case
  `O(nL)` and the estimator `h`/`B`-blind; and does O4 stay OPEN?
- **Result.** Yes, with two textual repairs. The imports are used exactly
  at their audited scopes (the source audits' repairs do not change any
  theorem, exponent or constant); the guard is used existentially for
  `h > L` and at the fixed word `g_S` for `h = L`, so the same-reads
  choice is harmless; `N_q^G >=` both gates and
  `N_q^G <= 3*2^29*10^8 N* <= 10^18 N*`; the `u+3` split is
  `2^{-(u+2)} <= 2^-u`; Theorem GS covers `h = L`, `L < h < 2L` and
  `h >= 2L` at `2^205` (general `delta` at `2^210`); the mean laws and the
  example recompute exactly; work is `O(nL)`; O4 stays OPEN. **R1:** the
  example's letter margins are `< tau_L`, not merely `< 2 tau_L`, and the
  singleton difference is signed. **R2:** only the `(P-sound)` item of the
  `PAIR300` note's Section 6.2 is discharged, not selector registration.
- **Epistemic class.** Independent audit of an analytical research note
  composing audited imports, with exact finite verification; not
  Lean-checked; no milestone completion; no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the
  contiguous circular uniform-start read model; `H_300` with
  `L >= 2000`; `u >= 3`; Definition P/V; the imports above at their
  audited scopes.
- **Evidence.** Sections 2-7; `verify_506_x10_o4_hguard_audit.py`
  (exact rational `ln` bounds, exact mean-law enumerations, the
  `h = L+1` example, the gate and work arithmetic); the source notes and
  audits in Section 1; the author's verifier rerun (45 checks pass).
- **Failed approaches.** Looking for a counterexample to the gate
  comparison at the boundary `L = 2000` (it holds with a huge margin);
  trying to make the guard's completeness unusable because the candidate
  is data-dependent (on the success event it is the fixed `g_S`, and the
  union bound does not need a split); extending the slice proof instead of
  guarding (the `h = L+1` example shows the population spacing step fails);
  reading `2 tau_L` as sufficient for the letter test (it is not; R1).
- **Recommended next packet.** Registration of `PAIR300G`/`VERIFY^{PG}_u`
  in the selector bookkeeping (`X3'`), or a lag bound growing inside
  `O(nL)`, or the same guarded composition on a wider sparse class.
- **Branch and commit.**
  `research/506-s50-o4hguardaudit-20261215`, based on
  `origin/research/506-s50-o4hguard-20261215` (`4cb75760`) with
  `origin/optimal-noisy` merged first; signed commits per `AGENTS.md`,
  pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**
