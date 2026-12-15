# Guarding `PAIR300` beyond the slice `B = L`: a composite branch `PAIR300G` that is `(P-sound)` uniformly in `B >= L` and `(P-complete)` on `H_300` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **research note; partial and unaudited. Option (1) of the packet at
the named-class scope of `PAIR300`: the non-located bounded-lag pair branch
`PAIR300` of [x10-o4-nonloc-506.md](x10-o4-nonloc-506.md) (audited PASS with
repair R1 in [x10-o4-nonloc-review-506.md](x10-o4-nonloc-review-506.md)),
composed with the audited whole-read guard `Psi_long` at exponent `u+3` on
its candidate, is `(P-sound)` uniformly for all `B >= L` and
`0 < delta <= 1/8` (Theorem GS, Section 6), stays `(P-complete)` on the
sparse class `H_300` at an explicit gate `N_q^G <= 10^18 N*` (Theorem GC,
Section 5), and keeps worst-case `O(nL)` work. It proves no decoder for
the rest of `U \ E_16` (gaps larger than `300`, more markers, non-`A`
background, `U \ SING`), no selector composition beyond the branch's own
Definition P clauses (Section 8), and no general lower bound; O4 stays
**OPEN**. Not Lean-checked.** Session 50, 2026-12-15, branch
`research/506-s50-o4hguard-20261215`, based on `origin/optimal-noisy`
(`4ddf082e`, integrating the `PAIR300` note and its audit).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506; milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output). No other noise rate is considered. No merged
note is edited except the gap-map progress entry of Section 9.

Companion exact verifier:
[verify_506_x10_o4_hguard.py](verify_506_x10_o4_hguard.py)
(standard library and `fractions.Fraction` only; exact
integer/`Fraction` arithmetic; no randomness; no floating point in any
decision).

Labels: **proved here** (argument from the literal read law and the
labelled audited imports), **imported audited** (proved in a named merged
note with an independent audit PASS at that scope), **verified finite**
(exact bounded computation; evidence only for the displayed instances),
**open**, **conjecture** (labelled; none is used).

## 0. Result

The audited `PAIR300` note proves (its Theorems C and Snd) that the
length-blind, worst-case `O(nL)`, non-located branch `PAIR300` is
`(P-complete)` on `H_300` (Definition 3.1 there: `A` except for singleton
`C, G, T`, directed gaps `T -> C` and `C -> G` at most `300`; `L >= 2000`)
at `N_q = 1000 L (u+2) <= 10^11 N*`, and slice `(P-sound)` at `B = L`
only. Its Section 6.2 records exactly what is missing for use at
`B > L`: an `h > L` guard in front of the branch. That guard already
exists in audited form: the whole-read test `Psi_long` of
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)
(independently audited PASS with repairs R-1..R-3 and verifier items
V-1..V-2) satisfies, at exactly `eps = 1/20`, completeness at `h = L`
(its Theorem COMP) and the strong `(GUARD)` for every `h > L` (its
Corollary SG-ALL, combining its Theorem SG-LONG for `h >= 2L` with
Theorem SG-2L of [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
for `L < h < 2L`), at constants `(C_G, C_0) = (2^29, 2^200)` for integer
exponent `u` and `2^205` in general-`delta` form. This note composes the
two audited objects and proves the composite branch's two Definition P
halves. No new estimator statistic is introduced; the new content is the
composition with exponent-shifted budgets and the explicit gate
comparison.

* **Definition (Section 3).** `PAIR300G_u` runs `PAIR300` verbatim
  (steps 0-5 of its Definition 3.2). If `PAIR300` would output a
  candidate `g`, the branch runs `Psi_long` at exponent `u+3` on
  `(Y_1..Y_n, g)` and releases `(g, C)` only if `Psi_long` accepts;
  otherwise it abstains. Its branch verifier recomputes both stages.
  The branch uses only `n, L, u` and the reads: it knows neither `h`
  nor `B`.
* **Theorem GC (`(P-complete)` on `H_300`; Section 5).** For
  `L >= 2000`, `u >= 3`, every `S in H_300(L)`, every `B >= L` and every
  `n >= N_q^G(L,u) := 2^29 L (u + 3 + ceil(log2 L))`,
  `PAIR300G_u` returns a verifier-accepted rotation of `S` with
  probability at least `1 - 2^-u`, in worst-case `O(nL)` work, and
  `N_q^G(L,u) <= 10^18 * N*(B,L,2^-u)`.
* **Theorem GS (full `(P-sound)`; Section 6).** For every
  `L >= 2`, `B >= L`, `u >= 3`, every `S in C_506` with `|S| <= B` and
  every `n >= 2^205 * N*(B,L,2^-u)`, the probability that
  `PAIR300G_u` returns a verifier-accepted word that is not a rotation
  of `S` is at most `2^-u`. In general-`delta` form
  (`0 < delta <= 1/8`): at exponent
  `u_delta = ceil(log2(1/delta)) + 2` and
  `n >= 2^210 * N*(B,L,delta)`, the same probability is at most
  `delta`.
* **Why a guard is needed at all (Section 2).** For `h > L` the letter
  and pair means change (denominators `h`, not `L`), and the slice
  proof's spacing deduction fails at the population level: for the
  length-`(L+1)` word with singleton `T, C, G` on an `A` background
  (gaps `100`, `200`), every letter mean is within `tau_L` of the
  `PAIR300` target (a fortiori within `2 tau_L`) and the present lag at
  each directed gap is strictly above the `PAIR300` midpoint, so the population classification
  outputs the length-`L` gap word, which is not a rotation of the
  length-`(L+1)` truth. This is a population statement about the
  `604` means, not a probabilistic lower bound; it shows the slice
  argument cannot extend as-is and an `h`-sensitive ingredient (here
  `Psi_long`'s boundary/letter/variance conjuncts) is required.

O4 stays **OPEN**: `H_300` is unchanged (gaps at most `300`, three
singleton markers, `A` background, `L >= 2000`), so the rest of
`U \ E_16`, the full selector composition, and every other O4 piece
remain open exactly as recorded in the gap map.

## 1. Setting and imports

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for
`a != b`, `alpha = 1/60`, `beta = 14/15`, `L >= 2`, `u >= 3` an integer,
`delta = 2^-u` unless stated otherwise, and `C_506`, `N*`, Definition P
and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md)
Sections 1, 1.2, 3.2 (imported audited). The estimator receives
`(n, L, delta)` and the reads (composition3 Section 1.1), so a branch
run at target exponent `u` may use `u` as a design parameter; it does
not receive `h` or `B`.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P (both clauses), Definition V, `C_506`, `N*` monotonicity in `B`, lower bound `N*(L,L,2^-u) >= 10^-8 L (u + ln L)` | composition3 Sections 1, 1.2, 3.2, `X5(3)` + audit | imported audited |
| (I-SHIFT) | `N*(B,L,2^{-(u+s')}) <= 5^{ceil(s'/2)} N*(B,L,2^-u)` for every `s' >= 0`; in particular the factor for `s' = 3` is `25`. General-`delta` form: for `u_delta = ceil(log2(1/delta)) + 2`, `N*(B,L,2^-u_delta) <= 25 N*(B,L,delta)` | composition3 `X2'(c)` (audited PROVED); general form (I7) of [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) Section 2 (audited PASS) | imported audited |
| (I-PAIR-C) | `PAIR300` is `(P-complete)` on `H_300`: for `S in H_300(L)`, `L >= 2000`, every `u' >= 3` and `n >= 1000 L (u'+2)`, it returns its verified rotation with probability `>= 1 - 2^-u'`; on its success event the output is the deterministic word `g_S` (step 5: `T` at `0`, gaps the two classified lags) | [x10-o4-nonloc-506.md](x10-o4-nonloc-506.md) Theorem C + [x10-o4-nonloc-review-506.md](x10-o4-nonloc-review-506.md) (PASS with repair R1) | imported audited |
| (I-PAIR-S) | Slice `(P-sound)`: at `B = L`, for every `L >= 2000`, every primitive length-`L` truth, `u' >= 3` and `n >= 10^11 N*(L,L,2^-u')`, `PAIR300` outputs a verified word that is not a rotation with probability at most `2^-u'` | x10-o4-nonloc Theorem Snd + audit (repair R1: `n = 0` abstains) | imported audited |
| (I-PAIR-RT) | `PAIR300` worst-case work at most `1210 nL` for `n >= 1`, `O(1)` at `n = 0` or `L < 2000`; length-blind deterministic function of `(n, L, reads)` | x10-o4-nonloc Definition 3.2 + audit Section 2 (exact count `n(1204L-180600)+604+L <= 1206 nL`) | imported audited |
| (I-GUARD-C) | `Psi_long` completeness: if `|S| = L`, `g` a rotation of `S` and `n >= 2^29 L (v + ln L)` (`v >= 3`), then `Pr[Psi_long_v accepts g] >= 1 - 2^-v` | guard-long Theorem COMP (audited PASS with repairs) | imported audited |
| (I-GUARD-S) | `Psi_long` strong `(GUARD)` for all `h > L`: for `S in C_506`, `|S| <= B`, `h > L` and `n >= 2^200 N*(B,L,2^-v)`, `Pr[exists length-`L` `g` : `Psi_long_v` accepts `g`] <= 2^-v`; general-`delta` form at `2^205` | guard-long Corollary SG-ALL (SG-LONG for `h >= 2L` + SG-2L for `L < h < 2L`; audited PASS with repairs) | imported audited |
| (I-GUARD-RT) | `Psi_long` is deterministic, uses neither `h` nor `B`, worst-case `O(nL)` word-RAM for `n >= 1` including preprocessing and output | guard-long Theorem SG-LONG statement + Section 3 runtime paragraph; SG-2L runtime (audited) | imported audited |
| (I-LN2) | `2/3 < ln 2 < 7/10` | x10-o4-nonloc (I-LN2) + audit (re-derived there) | imported audited |

No unaudited statement is used as a premise. In particular the
coefficient values `2^29`, `2^200`, `2^205`, `10^11`, `1000` and the
factor `25` are taken from the imports above at their audited scopes;
this note's verifier (Section 10) rechecks only the arithmetic that
combines them.

**Notation.** `h = |S|`. For a circular word `S` of length `h`,
`m_a(S)` is the multiplicity of letter `a` and
`N_d(a,c;S) = #{p in Z_h : S_p = a, S_{p+d} = c}` for `1 <= d < h`.
Per-read statistics are as in the `PAIR300` note:
`X_a(Y) = (1/L) #{i : Y_i = a}` and
`Z_d^{a,c}(Y) = (1/(L-d)) #{i in [0, L-d-1] : Y_i = a, Y_{i+d} = c}`.
Target means at the slice are
`mu_a^* = alpha + beta m_a^*/L` (`m_A^* = L-3`, `m_C^* = m_G^* = m_T^* = 1`),
`mu_0^* = alpha^2 + (7/225)/L`, `mu_1^* = mu_0^* + (196/225)/L`, and
tolerances `tau_L = 7/(15L)`, `tau_P = 98/(225L)` (x10-o4-nonloc
Section 3).

## 2. General-`h` means: why the slice argument stops (proved here)

**Lemma 2.1 (means for general `h`; proved here).** *Let `S` be any
circular word of length `h >= L`, `1 <= d < L`, letters `a, c`. Then*

```
E[X_a]       = alpha + beta * m_a(S)/h,
E[Z_d^{a,c}] = (1/h) [ alpha^2 h + alpha*beta*(m_a(S)+m_c(S))
                       + beta^2 * N_d(a,c;S) ].
```

*Proof.* Condition on the start `x`, uniform in `Z_h`. Each position
`p` occurs in exactly `L` pairs `(x,i)` with `x+i = p (mod h)`,
`i in [0, L-1]`; averaging `E[X_a|x]` over `x` with the factor
`1/(hL)` therefore gives `(1/h) sum_p K(S_p,a)`, which expands with
`K(s,a) = alpha + beta 1[s=a]` to the letter display. For pairs, each
`p` occurs in exactly `L-d` pairs `(x,i)`, `i in [0, L-d-1]`; the
factors `1/h` and `1/(L-d)` cancel that count, giving
`(1/h) sum_p K(S_p,a) K(S_{p+d},c)` with indices mod `h`; expanding
gives the pair display. `[]` (Verifier [C] checks this identity by
exact enumeration over starts at a toy with `h = L+1` and at
`h = L`.)

Two slice facts fail for `h > L`. First, the denominators are `h`, so
the true means are no longer the slice displays at `L`: the slice
deduction `|mu_a(S) - mu_a^*| < 2 tau_L` forcing
`m_a(S) = m_a^*` used the spacing `beta/L` at denominator `L`.
Second, the conditional letter mean
`E[X_a|x] = (1/L) sum_{i=0}^{L-1} K(S_{x+i},a)` is constant in `x`
only when the length-`L` window covers the whole truth (`h = L`);
for `h > L` it varies with `x`, so Lemma 2.2 of the `PAIR300` note
(the constant-conditional-mean variance bound) does not extend.
Lemma 2.1's displays are population means only; this note asserts no
variance bound for `h > L` (the guard import handles that regime, and
completeness is only needed at `h = L`).

**Population example (proved here from Lemma 2.1).** Let `L >= 2000`
and let `S'` be any length-`(L+1)` word with
`m_T = m_C = m_G = 1`, `m_A = L-2`, and directed gaps
`g(T->C) = 100`, `g(C->G) = 200` (e.g. `T, C, G` at positions
`0, 100, 300`, `A` elsewhere; `S'` is primitive since the singleton
`T` has multiplicity `1`). Then every letter mean of `S'` is within
`tau_L` of the slice target (a fortiori within `2 tau_L`): for a
singleton letter `|E[X_a] - mu_a^*| = beta (1/L - 1/(L+1)) =
beta/(L(L+1))`, and for `A` it is `3 beta/(L(L+1))`; both are
`< beta/(2L) = tau_L` for `L >= 6` (singleton: `1 < (L+1)/2`;
`A`: `3 < (L+1)/2`). For the pair `(T,C)` at
the true gap `d = 100` (`N_d = 1`, `m_T + m_C = 2`),

```
E[Z_100^{T,C}] - (mu_0^* + tau_P)
  = beta * [ (beta + 2 alpha)/(L+1) - (beta/2 + 2 alpha)/L ]
  = beta * (14L - 15) / (30 L (L+1))  >  0,
```

using `beta + 2 alpha = 29/30` and `beta/2 + 2 alpha = 1/2`; likewise
at `d = 200` for `(C,G)`. At every other `d in [1,300]`,
`E[Z_d] - (mu_0^* + tau_P) = 2 alpha beta (1/(L+1) - 1/L) - beta^2/(2L) < 0`.
So the population classification of `PAIR300` steps 3-4 applied to
the true means of `S'` passes the letter test and classifies exactly
the lags `100, 200` present: it would output the length-`L` word with
gaps `(100, 200)`, which is not a rotation of `S'` (lengths differ).
The slice proof of Theorem Snd therefore cannot extend beyond
`B = L` on the `604` means alone; an additional `h`-sensitive test is
necessary for uniform soundness of this branch family. (No claim is
made that `S'` lies in `C_506`, nor that `PAIR300` outputs this word
with high probability at the slice gate: both would need `h > L`
concentration inputs that are not asserted here.)

## 3. The guarded branch `PAIR300G`

**Definition 3.1 (`PAIR300G_u`; proved here as a definition).** On
input `(n, L, Y_1..Y_n)` at integer exponent `u >= 3` (the target
exponent, as in Definition V):

0. If `L < 2000` or `n = 0`, abstain (in `O(1)`).
1. Run `PAIR300` steps 1-5 verbatim (x10-o4-nonloc Definition 3.2:
   letter counts; bounded-lag pair counts at lags `1..300` for
   `(T,C)` and `(C,G)`; letter test at `tau_L`; present iff frequency
   exceeds the midpoint `mu_0^* + tau_P`; candidate `g` built from the
   singleton present lags `(d_1, d_2)` when they are singletons and
   the letter test passes, else abstain).
2. **Guard.** If step 1 produced a candidate `g`, run
   `Psi_long(Y_1..Y_n, g, u+3)` (I-GUARD-C/S/RT). Output
   `(g, C)` with certificate `C = (d_1, d_2)` iff `Psi_long`
   accepts; otherwise abstain. If step 1 abstained, abstain.

The branch verifier `VERIFY^{PG}_u` recomputes steps 0-2 and accepts
`C = (d_1, d_2)` iff the recomputed candidate is `g`, the letter test
passes, the present sets are the singletons of `C`, and
`Psi_long(Y_1..Y_n, g, u+3)` accepts. A *verified output* below means
acceptance by `VERIFY^{PG}_u`. The branch is deterministic and uses
only `(n, L, u)` and the reads, so it is length-blind: `h` and `B` do
not occur (the guard test itself is length-blind by (I-GUARD-RT)).

Two monotonicity facts drive everything below, and both are
structural (no probability):

* (M1) Guarded output implies unguarded `PAIR300` output of the same
  `g`: the guard only filters step-1 candidates.
* (M2) Guarded output implies `Psi_long_{u+3}` accepts `g`; in
  particular the guarded-output event is contained in the event
  `E_guard := {exists length-`L` `g` : Psi_long_{u+3} accepts `g`}`.

## 4. The gate versus `N*`

**Lemma 4.1 (gate comparison; proved here modulo (I-PV), (I-SHIFT),
(I-LN2)).** *Define, for `L >= 2000` and `u >= 3`,*

```
N_q^G(L,u) := 2^29 * L * (u + 3 + ceil(log2 L)).
```

*Then (a) `N_q^G(L,u) >= 1000 L (u+5)` (the `(I-PAIR-C)` gate at
exponent `u+3`) and `N_q^G(L,u) >= 2^29 L (u + 3 + ln L)` (the
`(I-GUARD-C)` gate at exponent `u+3`); (b) for every `B >= L`,*

```
N_q^G(L,u) <= 10^18 * N*(B,L,2^-u).
```

*Proof.* (a) `L >= 2000 > 1024 = 2^10`, so `ceil(log2 L) >= 11` and
`u + 3 + ceil(log2 L) >= u + 5`; with `2^29 >= 1000` the first bound
follows. Also `ln L = (ln 2)(log2 L) <= log2 L <= ceil(log2 L)`
since `ln 2 < 7/10 < 1` by (I-LN2); the second bound follows.

(b) By (I-LN2), `log2 L = (ln L)/(ln 2) <= (3/2) ln L`, so
`ceil(log2 L) <= (3/2) ln L + 1` and

```
u + 3 + ceil(log2 L) <= u + 4 + (3/2) ln L <= 3 (u + ln L),
```

the last step because `4 <= 2u + (3/2) ln L` for `u >= 3`. By (I-PV),
`N*(B,L,2^-u) >= N*(L,L,2^-u) >= 10^-8 L (u + ln L)`. Hence

```
N_q^G <= 2^29 * L * 3 (u + ln L) <= 3 * 2^29 * 10^8 * N*(B,L,2^-u),
```

and `3 * 2^29 * 10^8 = 161061273600000000 <= 10^18` (verifier [A],
exact integer arithmetic). `[]`

## 5. Theorem GC: `(P-complete)` on `H_300`

**Theorem GC (proved here modulo the Section 1 imports).** *For
`L >= 2000`, `u >= 3`, every `S in H_300(L)`, every `B >= L` and every
`n >= N_q^G(L,u)`, `PAIR300G_u` returns a verifier-accepted rotation
of `S` with probability at least `1 - 2^-u`, where
`N_q^G(L,u) <= 10^18 N*(B,L,2^-u)`. In particular this holds for
`S = S_U^(L)`.*

*Proof.* Fix `S in H_300(L)` and let `g_S` be the deterministic
rotation with `T` at `0` (`S` has a unique `T`, so this word is
well-defined; `g_S` is primitive since `S` is). By Lemma 4.1(a),
`n >= N_q^G` dominates both imported gates at exponent `u+3`:

* by (I-PAIR-C) at `u' = u+3`, `PAIR300` returns its verified output
  with probability `>= 1 - 2^{-(u+3)}`, and on that success event the
  output is `g_S` (its step 5 builds the `T`-at-`0` word from the
  recovered gaps);
* by (I-GUARD-C) at `v = u+3` applied to the fixed word `g_S`
  (a rotation of `S`, `|S| = L`), `Psi_long_{u+3}` accepts `g_S`
  with probability `>= 1 - 2^{-(u+3)}`.

`PAIR300G_u` fails to return a verified rotation only if the
`PAIR300` stage fails to output `g_S` or the guard rejects `g_S`
(the guard's input is data-dependent, but on the `PAIR300` success
event the candidate is the fixed word `g_S`, so the second event is
exactly the `(I-GUARD-C)` failure event for `g_S`). By the union
bound the failure probability is at most

```
2^{-(u+3)} + 2^{-(u+3)} = 2^{-(u+2)} <= 2^-u.
```

On the complementary event the output is `g_S` and
`VERIFY^{PG}_u` accepts by construction. The gate comparison is
Lemma 4.1(b). `[]`

Note the gate is larger than `PAIR300`'s own by the factor
`~2^29/1000`: the guard's completeness scale `2^29 L (v + ln L)`
dominates. This is the price of the front guard; it is still
`O(N*)` with the explicit constant `10^18` of Lemma 4.1(b).

## 6. Theorem GS: full `(P-sound)` uniformly in `B >= L`

**Theorem GS (proved here modulo the Section 1 imports).** *For
every `L >= 2`, `B >= L`, `u >= 3`, every `S in C_506` with
`|S| <= B`, and every `n >= 2^205 * N*(B,L,2^-u)`,*

```
Pr[ PAIR300G_u returns a VERIFY^{PG}_u-accepted g that is not a
    rotation of S ] <= 2^-u.
```

*Proof.* If `L < 2000` the branch abstains at step 0 and the
probability is `0`. Assume `L >= 2000` and
`n >= 2^205 N*(B,L,2^-u)`. Write `h = |S|`.

*Case `h = L` (slice).* By (M1) a guarded wrong output is an
unguarded `PAIR300` wrong output. By (I-SHIFT) with `s' = 3`,
`N*(L,L,2^{-(u+3)}) <= 25 N*(L,L,2^-u) <= 25 N*(B,L,2^-u)`, so
`n >= 2^205 N*(B,L,2^-u) >= 10^11 N*(L,L,2^{-(u+3)})` because
`25 * 10^11 <= 2^205` (verifier [A]: `2^205 > 2^200 > 10^60`).
(I-PAIR-S) at `u' = u+3` bounds the probability by
`2^{-(u+3)} <= 2^-u`.

*Case `h > L`.* By (M2) a guarded output (which is automatically
wrong, since `|g| = L < h`) is contained in `E_guard`. By
(I-SHIFT) with `s' = 3`,
`N*(B,L,2^{-(u+3)}) <= 25 N*(B,L,2^-u)`, so
`n >= 2^200 N*(B,L,2^{-(u+3)})` because
`25 * 2^200 <= 2^205` (since `25 < 32 = 2^5`). (I-GUARD-S) at
`v = u+3` (Corollary SG-ALL: `h >= 2L` by SG-LONG and
`L < h < 2L` by SG-2L, both audited) bounds
`Pr[E_guard] <= 2^{-(u+3)} <= 2^-u`. `[]`

**Corollary GS-delta (general `delta`; proved here modulo imports).**
*Let `0 < delta <= 1/8`, `u_delta = ceil(log2(1/delta)) + 2 >= 5`
(estimator receives `delta`, composition3 Section 1.1). For every
`L >= 2`, `B >= L`, `S in C_506` with `|S| <= B` and
`n >= 2^210 * N*(B,L,delta)`, `PAIR300G_{u_delta}` returns a wrong
verified word with probability at most `delta`.*

*Proof.* By (I-SHIFT) in general-`delta` form,
`N*(B,L,2^-u_delta) <= 25 N*(B,L,delta)`, and
`25 * 2^205 <= 2^210`; so the hypothesis implies the hypothesis of
Theorem GS at `u = u_delta`. The conclusion probability is at most
`2^-u_delta = (1/4) 2^{-ceil(log2(1/delta))} <= delta/4 <= delta`.
`[]`

Together Theorems GC and GS make `PAIR300G` a promise-certified
branch in the sense of Definition P (with verifier
`VERIFY^{PG}_u`): home class `H_q = H_300`, `c_q = 10^18`,
`C_0 = 2^205` (integer-`u` form) / `2^210` (general-`delta` form),
for its two clauses at their stated scopes. This discharges the
`(P-sound)` item Section 6.2 of the `PAIR300` note left open for this
branch (full `(P-sound)` for `B > L` in place of the slice-only
clause), and nothing else: the selector registration of Section 6.2
remains open (Section 8).

## 7. Runtime and length blindness

**Proposition 7.1 (proved here modulo (I-PAIR-RT), (I-GUARD-RT)).**
*`PAIR300G_u` is deterministic, uses neither `h` nor `B`, and has
worst-case word-RAM work `O(nL)` for `n >= 1` (and `O(1)` at
`n = 0`). Its verifier `VERIFY^{PG}_u` has worst-case `O(nL)` work.*

*Proof.* Step 0 is `O(1)`. For `L >= 2000`, `n >= 1`: step 1 costs at
most `1210 nL` by (I-PAIR-RT); step 2 runs only when a candidate was
produced and costs `O(nL)` with an absolute constant by
(I-GUARD-RT) (per-candidate; exactly one candidate is ever tested).
The verifier recomputes both stages once, again `O(nL)`. Only
`(n, L, u)` and the reads are consulted. `[]`

The absolute constant in the `Psi_long` runtime is the imported one
(guard-long Section 3 itemises its conjuncts; no new constant is
derived here). The `PAIR300` part retains its audited explicit bound
`<= 1210 nL`.

## 8. What remains open, honestly

* **The class is still `H_300`.** The guard adds no completeness:
  gaps beyond `300`, more than three markers, other marker letters,
  non-`A` background, `U \ SING`, and `L < 2000` (where the branch
  abstains) are untouched. `H_300` contains `S_U^(L)` (imported
  audited) but does not cover the `R > 1/4` part of `U \ E_16`.
* **Selector composition.** Theorem GC/GS are the branch's own
  Definition P clauses with verifier `VERIFY^{PG}_u`. Registering
  this verifier/certificate type in the full selector of
  composition3 (one union slot at exponent `u >= t+s`, dispatch
  scheduling, the shared `VERIFY_u` interface) is the standard
  bookkeeping of composition3 Proposition X3', not reproved here;
  per the audited `PAIR300` audit, selector verification calls are
  counted separately from branch work. Nothing here claims the
  composed selector's target `T`.
* **Constants are explicit but enormous.** `c_q = 10^18` and
  `C_0 = 2^205`/`2^210` are dominated by the composition budgets
  already on record (guard-long Section 7.4: slice constants
  `<= 3*10^13 < 2^205`, tag mechanism `5*2^205 <= 2^208`,
  `125*2^208 < 2^4148`); no recomputation of the global selector
  constant is made here.
* **No lower bound and no obstruction is proved.** Section 2 is a
  population computation for the `604` `PAIR300` means; it does not
  lower-bound any estimator, and the guard's existence shows the
  `h > L` difficulty for this branch is an artifact of the slice
  proof, not of the branch statistic.

Hence O4 stays **OPEN** as a leaf: this packet closes the full
Definition P soundness clause for the named branch on `H_300`
uniformly in `B >= L`, and proves no decoder on `U \ E_16` in
general.

## 9. Gap-map update

*Gap-map update made by this packet:* one progress paragraph under
O4 in [m2-gap-map-506.md](m2-gap-map-506.md), before the
"Closes M2 if proved?" line. The O4 label is unchanged (OPEN).

## 10. Finite verifier

`python3 docs/research/verify_506_x10_o4_hguard.py`
(standard library and `fractions.Fraction`; exact
integer/`Fraction` arithmetic; no randomness; no floating point in
any decision):

* [A] Combination constants: shift factor `5^{ceil(3/2)} = 25`;
  `25 * 10^11 <= 2^205`; `25 * 2^200 <= 2^205 < 2^210`;
  `25 * 2^205 <= 2^210`; `3 * 2^29 * 10^8 <= 10^18`; the
  `2^{-(u+3)} + 2^{-(u+3)} = 2^{-(u+2)}` allocation identity on a
  grid of `u` (the all-`u` step is the algebra in Section 5).
* [B] Gate domination: `2^10 < 2000`; `ceil(log2 L) >= 11` for
  `L >= 2000` (via `2^ceil(log2 L) >= L`, exact integer check on a
  grid plus the proved monotonicity); `2^29 >= 1000`; and
  `N_q^G >= 2^29 L (u+3+ln L)` reduced to the exact integer fact
  `2^{ceil(log2 L)} >= L` together with `ln 2 < 7/10` (imported;
  no log is evaluated).
* [C] General-`h` mean laws (Lemma 2.1) by exact enumeration over
  starts: at a toy `L = 5`, `h = 6` word and at `h = L`, the double
  average over starts and read positions of the channel transition
  probabilities `K` equals the display, for all letters and the
  marker pairs (exact `Fraction` equality). The `h = L+1`
  population example is checked on its exact rational differences:
  A-letter difference `3 beta/(L(L+1)) < 2 tau_L` and present-lag
  excess `beta (14L-15)/(30 L (L+1)) > 0` as `Fraction` identities
  for grid values of `L` (the all-`L` step is the cross-multiplied
  algebra in Section 2).
* [D] Note-text and gap-map status checks: this note states
  `PAIR300G`, `N_q^G`, `c_q = 10^18`, `C_0 = 2^205`/`2^210`, O4
  OPEN, unaudited; the gap-map O4 entry cites this note and retains
  the OPEN label (the gap-map verifier
  `verify_506_m2_gap_map.py` is run separately).

The computations in [A]-[C] are exact instances of the proved
algebra (boundary/monotonicity steps are proved in the text), not
sampling evidence; they verify the combination arithmetic, not the
imported theorems.

## 11. Honesty

**Proved here (from the literal read law and the labelled audited
imports):** Lemma 2.1 (general-`h` means), the population example of
Section 2, Lemma 4.1, Theorem GC, Theorem GS and Corollary GS-delta,
Proposition 7.1. The composition argument is elementary: monotonicity
(M1)/(M2) plus two union bounds.

**Verified finite (exact, bounded; evidence only for the displayed
instances):** verifier blocks [A]-[D]. Block [C]'s toy mean
enumeration is evidence for the displayed instances; the general
mean identity is proved in Section 2.

**Imported audited:** the statements of the Section 1 table at their
scopes, in particular (I-PAIR-C/S/RT) at `B = L` and
(I-GUARD-C/S/RT) for all `h > L`. No statement is used beyond its
audited scope: `Psi_long` completeness is used only at `h = L` for a
fixed rotation, its soundness only for `h > L` in the existential
form, and `PAIR300` slice soundness only at `h = L`.

**Open:** every item of Section 8, including the selector
registration and the rest of `U \ E_16`. **This note has not been
independently audited and is not Lean-checked. No leaf is upgraded;
O4 stays OPEN; no general lower bound and no milestone completion
is claimed.**

## Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaf O4: give
  `PAIR300` (length-blind, `<= 1210 nL`, `(P-complete)` on `H_300`,
  slice `(P-sound)` only) a front guard or modified statistic so the
  combined branch is `(P-sound)` uniformly in `B >= L` and
  `0 < delta <= 1/8` (estimator knows neither `h` nor `B`), stays
  `(P-complete)` on `H_300` (or an explicit subclass) at
  `n <= c_eff N*` with explicit constants, and keeps worst-case
  `O(nL)`.
- **Result.** Option (1) at the named-class scope, exact,
  unaudited. `PAIR300G_u` = `PAIR300` plus `Psi_long` at exponent
  `u+3` on its candidate (Definition 3.1). Theorem GC:
  `(P-complete)` on `H_300` at
  `N_q^G = 2^29 L (u+3+ceil(log2 L)) <= 10^18 N*(B,L,2^-u)` for every
  `B >= L`, `L >= 2000`. Theorem GS: full `(P-sound)` uniformly in
  `B >= L` with `C_0 = 2^205` (integer `u`) / `2^210`
  (general `delta`). Worst-case `O(nL)`; length-blind. The slice
  proof's failure for `h > L` is exhibited at population level
  (Section 2). Not proved: gaps `> 300`, more markers, non-`A`
  background, `U \ SING`, `L < 2000` decoding, or the selector
  composition beyond the branch clauses. O4 stays **OPEN**.
- **Epistemic class.** Analytical research note composing audited
  imports, with exact finite verification of the combination
  arithmetic; not Lean-checked, not independently audited, no
  milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock;
  `L >= 2000` for the home class (branch abstains below); `u >= 3`;
  Definition P/V; the imports of Section 1 at their scopes.
- **Evidence.** Sections 2-7;
  `verify_506_x10_o4_hguard.py` (exact checks in blocks [A]-[D],
  including exact start-enumeration of the general-`h` mean laws at
  toys and the exact gate/shift constants).
- **Failed approaches.** Shrinking `PAIR300`'s fixed tolerances
  `tau_L, tau_P` to any fixed `c/L` with `c > 0` (for all sufficiently
  large `L` the length-`(L+1)` example of Section 2 still passes at
  population level, its mean shifts being `Theta(1/L^2)`; while a
  tolerance `o(1/L)` is not reliably met at the completeness gate
  `Theta(L u)`); a
  letter-mean-only guard (proportion-matched lengths such as
  `h = 2L` with doubled multiplicities have identical letter means,
  so letter means alone cannot certify `h = L` — recorded as the
  reason the guard must be the whole-read `Psi_long`, whose
  boundary/variance conjuncts are `h`-sensitive); extending Lemma
  2.2's variance bound to `h > L` (its proof uses constancy of the
  conditional mean, false for `h > L`).
- **Recommended next packet.** An independent audit of this note
  (in particular the (M1)/(M2) subset steps, the `u+3` budget split
  in Theorem GC, the existential use of (I-GUARD-S) for the
  data-dependent candidate, and the scope of the general-`delta`
  conversion); then registration of `PAIR300G`/`VERIFY^{PG}_u` in
  the selector bookkeeping, or a lag bound growing inside `O(nL)`,
  or the same composition for a wider sparse class.
- **Branch and commit.** `research/506-s50-o4hguard-20261215`,
  based on `origin/optimal-noisy` (`4ddf082e`); signed commits per
  `AGENTS.md`, pushed to `origin` by the ssh URL.
