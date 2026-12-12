# Independent audit of the `B = L` certificate note: the dense soundness import is valid, the per-truth TV separation holds, and the `(GUARD_BL)` equivalence needs a fixed-candidate repair (#506)

Status: **independent audit, session 49, 2026-12-12, branch
`research/506-s49-blcaudit-20261212`, based on `origin/optimal-noisy` at
`acea661d` (newest tip, fetched and fast-forwarded before committing;
merge safety rechecked there).** Audited: `docs/research/full-read-bl-certificate-506.md`
and `docs/research/verify_506_full_read_bl_certificate.py` at `eb9e9fb2`,
and the repairs `d5986234` to `full-read-global-guard-506.md` and
`verify_506_full_read_global_guard.py`, all on
`origin/research/506-s49-blcert-20261212` (I did not edit that branch).
This audit writes its own note and its own verifier,
[`verify_506_full_read_bl_certificate_audit.py`](verify_506_full_read_bl_certificate_audit.py)
(59 exact checks, no Monte Carlo, independently coded). No Lean, no
manuscript change, no merge into `main`, no GitHub post. Exactly
`epsilon = 1/20`; no other noise rate. Overall verdict: **PASS with
repairs** (items 2, 3, 4, 7 pass; items 1, 5, 6 need the repairs listed).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

Sources read on `origin/optimal-noisy` at their audited statements (links
point at the copies on this branch):
[full-read-global-guard-506.md](full-read-global-guard-506.md) with
[full-read-global-guard-audit-506.md](full-read-global-guard-audit-506.md)
(the repair list of §8);
[dense-long-read-sound-506.md](dense-long-read-sound-506.md) with
[dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md)
(`G*`, `C0 = 2^42`, Theorem 5.1, Theorem 6.1, Remark 8.2);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P/V,
`X5`, `X10'`, Theorem 3.3', Theorem 3.1'');
[full-read-pairwise-guard-506.md](full-read-pairwise-guard-506.md) with
[full-read-pairwise-guard-audit-506.md](full-read-pairwise-guard-audit-506.md)
(Theorem 1 `(2.A)`, `(GUARD_BL)`, `(BL-GAP)`);
[full-read-bl-gap-506.md](full-read-bl-gap-506.md) with
[full-read-bl-gap-audit-506.md](full-read-bl-gap-audit-506.md) (Theorem A,
Theorem B, the diagonal remark);
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md) (`U(L)` and
the `Theta(L^3)`/`Theta(L^2)` families);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) with
[full-read-blocks-abstain-audit-506.md](full-read-blocks-abstain-audit-506.md)
(the `S_a` family);
[short-read-branch-506.md](short-read-branch-506.md) with
[short-read-branch-audit-506.md](short-read-branch-audit-506.md)
(`C0 = 2^4096`, `c_q <= 2^4140`, `L < 400`);
[full-read-degeneracy-sharp-rate-506.md](full-read-degeneracy-sharp-rate-506.md)
with [full-read-degeneracy-audit-506.md](full-read-degeneracy-audit-506.md)
(the `B = L` sharp-rate note), and
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) with its
audit (`X5(3)`).

Labels: **proved here** (argument in this audit), **imported (audited)**
(proved in an audited note named), **verified finite** (exact bounded
computation, evidence only), **open**.

## 0. Summary of verdicts

| Item | Verdict |
|---|---|
| 1. Global-guard repairs match the audit's list and add nothing new | **PASS with one residual repair**: all six §8 repairs are applied; the row-mean scope is still missing in the route-(b) bullet and the ledger |
| 2. `(P-sound)` of `X10'` via `G*` (Theorem 3.3), absolute `C0 = 2^42`, no `L`/`B`/`h` dependence | **PASS** |
| 3. Per-truth TV separation and the non-transfer of the Definition-3.1 coupling | **PASS** (one loose attribution: the inequality used is the affinity bound, weaker than Bretagnolle-Huber) |
| 4. Proposition 6.1 / `G*` not `(P-complete)` on `H_10` at the `B = L` scale | **PASS** (about `G*` only; no general impossibility) |
| 5. Equivalence of `(GUARD_BL)` with the soundness half, and the `L < 400` proof | **PASS with repairs**: the factor `5` is right, `C_G` uses the `X5(3)` *upper* side, and direction (b) needs a fixed-candidate repair; Theorem 6.2 holds for `L < 400` |
| 6. Verifier runs, exact where claimed | **PASS with repair**: it runs (37 checks), but block D's logarithm bracket is reversed below 1; with a corrected bracket the two claims still hold |
| 7. Merge safety | **PASS**: clean merge into `acea661d`, two commits, no merge commits |

No central claim of the note is false. The repairs concern prose scope
(item 1), one constant's justification and one composition step (item 5),
one verifier block (item 6), plus the further items of §8.

## 1. The global-guard repairs

**Verdict: PASS with one residual repair.** The audit's §8 list is six
items. The repair commit `d5986234` applies exactly those six:

1. **Row-mean scope of Theorem P** (§0 and §2.1 of the repaired note):
   "every fixed-alignment table statistic that is a mean of span-`<= b`
   row functions", with the explicit sentence that arbitrary joint
   functions of the table are outside `F_b^{pos}`.
2. **Diagonal.** The hypothesis `8 <= s(L)` is dropped: the corollary now
   takes `0 <= s(L) < (L-2)/2` and `b(L) = max(8, s(L))`, noting that
   `b = 8` needs only `L > 18`. This is the audit's §1.2 completion remark.
   My verifier [F] checks the boundary: at `L = 19`, `8 < (L-2)/2` and
   `L > 2*8+2`; at `L = 18` the pair condition fails.
3. **Per-inserted-letter counts.** §5.3 now says `(L+1)^2 L` and
   `L^2 + (L+1)^2` per fixed inserted letter (`28830`/`1861` at `L = 30`),
   and records the all-letter instrumented `115320` naive versus `19500`
   shared. My [G] rechecks `28830`, `1861`, `4*28830 = 115320`, and
   `19500 < 115320/3`.
4. **Theorem S hypotheses.** The theorem now states `u >= 3` and
   `|R_j| = O(L)`, and gives the honest `O(nL sum_j |R_j| polylog)` form
   without the length hypothesis.
5. **Bracketing lemma.** Lemma B is added, with the binary/atanh proof.
6. **Verifier repairs.** `e` is now the exact partial sum `13700/5040`
   plus the tail `(9/8)/8!` (the old intermediate `tail < 1/40000` is not
   claimed: it is false, [H]), `ln 2 > 2/3` is checked in code, and the
   vacuous doubled-pair `True` check is replaced by an explicit one.

The repaired verifier runs here in 15.8 s and prints
`OK: 55 full-read-global-guard checks passed`, matching the note's updated
recorded count (the note says 18 seconds; timing is not a check). Nothing
mathematical was added beyond the audit's list: the revision paragraph is
a status note and Lemma B is repair 5 itself.

**Residual repair.** The row-mean scope is still violated in two places:
the §9.2 route-(b) bullet still says Theorem P is "closing every
fixed-alignment table idea with the doubled family", and the Ledger
Result still says "(covers all fixed-alignment tables; ...)". Both are the
same overreach the audit's §1.3 asked to remove; the repaired §0/§2.1/
corollary now contradict them. The fix is textual: say "row-mean" in both.

## 2. `(P-sound)` of `X10'` via `G*` (Theorem 3.3)

**Verdict: PASS.** The audited note's Theorem 3.3 is the audited Theorem
5.1 of the dense note plus one observation: `G*` abstains whenever a guard
fails, so on a guard failure the probability of a wrong verified output is
`0`, and on a guard pass Theorem 5.1's hypotheses hold.

I re-derived the guard implications at `n >= 2^42 N*(B,L,2^-u)`:

- `u <= n`: for `B > L`, `n >= C0 c_B B^4 u/L >= C0 c_B L^3 u >= u`
  because `C0 c_B L^3 >= 2^42 * 8/52500 >= 1` (`L >= 2`); for `B = L`,
  `n >= C0 10^-8 L u >= u` because `C0 10^-8 L >= 2^42 * 10^-8 * 2 > 1`.
- `n >= 4`: `N* >= 1` (dense audit repair 2) and `C0 = 2^42`.
- `D <= n/4`: either the guard fails, in which case `G*` abstains and the
  wrong-output probability is `0`, or it holds; at `R4`-scale inputs the
  note's `X5(2)` chain proves it holds from `C0 c_B K u >= 4`.
- `U >= h`: if `B > L`, `X5(2)` gives `nL >= C0 c_B B^4 u >= C_U B^4 u`,
  so `B` is feasible in the maximum defining `U` and `U >= B >= h`; if
  `B = L`, then `h = L` and the explicit guard `U >= L` gives `U >= h`.
  This is exactly the `B = L` singleton case the dense audit repaired.

The union bound is `2^{-u-7} + 2^{-u-4} + 2^{-u}/4 = 2^{-u}(41/128) < 2^{-u}`
([C]); it contains no `L`, `B` or `h`. The step-1 guards are functions of
`(n,L,u)` only, later abstentions only remove outputs, and `h` enters the
proof only through `h <= B`. `C0 = 2^42`
satisfies the four numerical requirements `C0 >= 2^22`,
`C0 c_B >= C_U`, `C0 10^-8 2 >= 1`, `C0 c_B K u >= 4` at `K = 3`, `u = 3`
([C]); no term involves `L`, `B`, `delta` or `h` beyond monotone quantities
bounded at their minima. The dense audit already reached this verdict
("There is no hidden `L`-, `B`- or `h`-dependence"), and its repairs (mesh
exponent, `N* >= 1`, `B = L` singleton, sparse verifier) do not change the
statement: the `B = L` singleton is precisely the case used here, and the
mesh repair is internal to the proof.

One scope remark: Theorem 3.3 does not make `G*` an `X10'` branch, since
`(P-complete)` fails (item 4). The note says this; the words "the soundness
half of `X10'` is discharged for this branch" are correct only in the
sense of the `(P-sound)` clause.

## 3. The per-truth TV separation and the non-transfer

**Verdict: PASS.** Proposition 2.1: with `n0 = N*(h,L,2^-u)` and the
audited pairwise bound `(2.A)` `n0 D(q_g,q_S) >= ((u-2) ln 2)/2`, at
`n >= C0 n0`,

```
nD >= C0 (u-2) ln2 / 2,
TV(q_S^{tensor n}, q_g^{tensor n}) >= 1 - rho_n
   = 1 - e^{-nD} >= 1 - 2^{-C0(u-2)/2}.
```

The affinity of iid products is `rho_n = rho^n = e^{-nD}` exactly. The
inequality `1 - TV <= rho` is the elementary affinity bound
(`sum_x min(P,Q) <= sum_x sqrt(PQ)`), weaker than the Bretagnolle-Huber
inequality (`1 - TV <= sqrt(rho)`); both are valid, so the attribution is
loose but the conclusion holds. `D > 0` because `q_g = q_S` would force
`p_g = p_S` by invertibility of `K`, impossible cross-length (`nstar8`
Proposition 4.1, audited). The specialisations are exact:
`C0 = 2, u = 3` gives `1/2`, `C0 = 10, u = 3` gives `15/16` ([A]).

Corollary 2.2: the Definition-3.1 refutation (Theorem 3.3') compares two
truths at one common `n` and uses `TV <= n * O(L/h_k) -> 0`. Under
Definition P the soundness clause for `S_k` is only required at
`n >= C0 N*(B,L,2^-u)` with `B >= h_k`, hence (by `X5(2)`) at
`n = Omega(h_k^4 u/L)`, where Proposition 2.1 gives `TV >= 1/2` for
`C0 >= 2`. Both bounds are consistent (the coupling's upper bound is huge
at that `n`), so the old coupling gives no obstruction under Definition P.
This is exactly the reason recorded in the dense audit's Remark 8.2 repair.
No `B`-dependence is hidden: `N*(B)` enters only by monotonicity
from `B >= h`.

## 4. The dense completeness obstruction (Proposition 3.4)

**Verdict: PASS.** Suppose `G*` were `(P-complete)` on `H_10` with absolute
`c_q`. At `u = 3`, `B = L`, the branch's threshold satisfies
`N_q(L,L,3) <= c_q N*(L,L,1/8) <= c_q 15000 L(3 + ln L)` by the audited
`X5(3)` upper bound. At `n = ceil(N_q(L,L,3)) <= c_q 15000 L(3+lnL) + 1`,
for all sufficiently large `L`,

```
n < 4^{L+1} = 4D,   hence D = 4^L > n/4,
```

so the `D > n/4` guard makes `G*` abstain, contradicting success
probability `>= 1 - 2^-3 = 7/8`. The base inequality
`15000 L(3+lnL) < 4^{L+1}` at `L = 30` with a rigorous `ln 30` bracket, its
monotonicity in `L`, and the absorption of `c_q = 2^4148` at `L = 2500`
are checked in [B]; I reproduce all three independently.

This is a statement about `G*` as defined, with its guard: it shows that
this branch's `D = 4^L` tensor training step cannot be allocated at the
sharp `B = L` scale. It is not a general impossibility: a sparse
implementation of the step, or a different branch, is not ruled out, and
the note says so explicitly ("A failed construction is not an impossibility
proof"). The `(P-complete)` half of `X10'` remains **open**.

## 5. `(GUARD_BL)` and the soundness half

**Verdict: PASS with repairs.** Proposition 6.1 has two directions.

*(a) `X10'` implies `(GUARD_BL)`.* Correct. Run the `X10'` branch and accept
iff it returns a verified `g'` that is a rotation of `g`. `(P-sound)` gives
`(G-sound, fixed candidate)` with `C0 = C_{0,10}`, and the accept event for
a fixed `g` is contained in the branch's wrong-output event (if `g` is not
a rotation of `S`, a rotation of `g` is not either). For `(G-complete)`,
`(P-complete)` at `B = L` gives success at `N_q <= c_10 N*(L,L,2^-u)`, and
the needed upper bound on `N*` is the `X5(3)` **upper** side
`N*(L,L,2^-u) <= 15000 L(u+lnL)`, not the lower side `10^-8 L(u+lnL)` that
the note cites. Since `15000 <= 10^8` ([C]), the stated `C_G = c_10 10^8`
is valid; only its justification is wrong.

*(b) `(GUARD_BL)` plus a slice-sound branch implies `(P-sound)` of the
composed branch.* The factor-`5` arithmetic is right: `X2'(c)` at `s' = 1`
gives `N*(2^{-(u+1)}) <= 5 N*(2^-u)`, so `C0 = 5 max(C0_guard, C0_slice)`
supplies `n >= max(...) N*(B,L,2^{-(u+1)})`; the `h = L` case is the slice,
and emits only `|g| = L`.

The `h > L` case, however, is not established from `(G-sound, fixed
candidate)` when `g` is the data-dependent output of `q0`. Fixed-candidate
soundness is a per-word statement averaged over the reads; conditioning on
`q0` having output `g` changes the read distribution. A guard whose
acceptance probability is `<= 2^-u` for every fixed `g` can still accept the
adaptively produced `g` with high probability (take a guard that accepts
exactly `g = g(Y)`), so no union bound or conditioning argument is stored
in the note. What is missing is one of: a guard soundness notion uniform
over the candidate (or holding conditionally on the candidate), independent
read splits for `q0` and the guard (a larger constant), or a `q0` whose
output does not depend on the guard's reads. Direction (a) does not have
this problem because there `Psi` ignores `g` except for the final
comparison.

Consequently the sentence "the certificate-first route is not a shortcut
around `(GUARD_BL)`; it is `(GUARD_BL)`" is stronger than what is proved:
the equivalence is with `(GUARD_BL)` plus a uniform-in-candidate strengthening
of `(G-sound)`, up to the slice.

*Theorem 6.2.* Correct for `L < 400`. The short-read branch has
`N_q(L,L,u) = 2^4096 L^3 u`, `C0 = 2^4096` soundness and `(P-complete)`
with the audit's repaired proof, so `(G-complete)` holds at
`C_G = 2^4096 * 400^2`: `400^2 (u+lnL)/u >= L^2` for `L < 400`, `u >= 3`
(the worst spot `L = 399`, `u = 3` is checked exactly in [C]). `(G-sound)`
is the branch's `(P-sound)`. For `L >= 400` the short-read constants are
`L`-dependent and `(GUARD_BL)` is **open**.

## 6. The audited verifier

**Verdict: PASS with repair.** `python3
docs/research/verify_506_full_read_bl_certificate.py` runs in 0.4 s and
prints `OK: 37 full-read-bl-certificate checks passed`, as recorded. It is
standard library only; blocks A, B, C and E are exact
`Fraction`/integer arithmetic; the `[info]` line in D is display only.

**Repair (block D, exactness).** `ln_bounds` normalizes `x` to `m in [1,2)`
as `x = m 2^e`. When `e < 0` (i.e. `x < 1`) the code still returns
`e*l2lo + ...` as the lower endpoint and `e*l2hi + ...` as the upper one.
Because `l2lo < l2hi` and `e < 0`, this is reversed:
`e*l2lo > e*ln2 > e*l2hi`. Every `qg[y] < 1` and many `qS[y]/qg[y] < 1`,
so the KL and mean-gap brackets of block D are not certified as computed.
At `x = 1/2` the returned pair is `(-l2lo, -l2hi)` with `-l2lo > -l2hi`
(exactly checked in [D]). With the two `ln 2` bounds swapped for `e < 0`,
the same computation gives `KL in (0,10^-6)` and mean gap in `(0,1/8)`
([D]); so the two conclusions are true, but the recorded check does not
establish them. Repair: swap the `ln 2` bounds when the exponent is
negative (or bracket `ln x` by `sign * ln(max(x,1/x))`).

## 7. Merge safety

**Verdict: PASS.** Fetched the newest `origin/optimal-noisy` tip
`acea661d` (after the branch's base `763a5167`; the audited branch's base
`4bd54f36` is an ancestor). The audited branch adds two commits, both under
`docs/research/`, disjoint from the tip's files:

```
$ git merge-tree --write-tree origin/optimal-noisy eb9e9fb2
48ecfcaa27731526bbff516bc61ed3f26e84fc5a
$ echo $?
0
$ git rev-list --count origin/optimal-noisy..eb9e9fb2
2
$ git log origin/optimal-noisy..eb9e9fb2 --merges --oneline | wc -l
0
$ git log --oneline origin/optimal-noisy..eb9e9fb2
eb9e9fb2 Certificate-first at B = L: ...
d5986234 Apply the global-guard audit repairs: ...
```

No merge commit, no `main` merge, no conflict.

## 8. Further repairs collected

These are outside the seven packet items but belong to the same note.

- **Theorem 7.1 and `L >= 400`.** The note says the short-read branch is
  promise-certified "at every fixed `L`" with `C0 = 2^4096`, citing
  `short-read-branch-506.md` Theorem 7.1. That theorem is for `L < 400`,
  and its audit records a FAIL for the claim that `C0 = 2^4096` works for
  every `L >= 2`: `c_L` decays like `(28/31)^{2L}` while `K4` grows, so the
  fixed numeral eventually fails. For `L >= 400` the branch is
  promise-certified at best with an `L`-dependent constant (the hidden work
  constant `2^{O(K4(L))}` is finite per `L`), which is enough for `O(nL)`
  at fixed `L` but not for the stated `C0`. Repair: qualify that clause by
  `L < 400`.
- **Lemma B's `polylog` word bound.** With `A` of `O(L)` bits and words of
  `Theta(log(nL))` bits, exact rational arithmetic on `A` costs
  `Omega(L/log(nL))` words per operation, so `O(polylog(nL))` beyond
  reading `A` is not established when `L` is much larger than `log n`.
  Under the dense guard `L = O(log n)` it is fine. Theorem S's displayed
  `O(MnL^2 polylog)` bound is unaffected: even `O(L^2 log n)` per bracket
  over `Mn` brackets is absorbed. Repair: state the lemma under
  `L = O(log n)` or weaken its cost to what the theorem needs.
- **Lemma 3.2 and ties.** Definition 3.1(2) bounds the probability of being
  *strictly below* the maximum score, but the proof uses that the emitted
  `g` is the maximum-score member and that `q_S` is then not the maximum.
  If `q_S` ties with `g`, `q_S` is not strictly below and is not charged.
  Repair: state that the emitted law is the selected maximum under the
  fixed tie order (or bound the "not selected" event instead of "strictly
  below").
- **`S_a` scope.** §5.1 says "for every `C0` and `u`"; the blocks-abstain
  audit states `C0 >= 1`, `u >= 3`. Harmless, but the exact scope is
  `C0 >= 1`.

## 9. Finite verifier of this audit

`python3 docs/research/verify_506_full_read_bl_certificate_audit.py`
(standard library only, 0.5 s, 59 exact checks, no Monte Carlo). It checks:
[A] the TV exponent on a grid, the worst spot `(2,3)` and the exact
`1/2`, `15/16` values; [B] `15000 L(3+lnL) < 4^{L+1}` at `L = 30` and at
`c_q = 2^4148`, `L = 2500`, with rigorous `ln` brackets and the exact
monotonicity algebra; [C] the `(P-sound)` constants, the `X5(3)` direction
`15000 <= 10^8`, and the Theorem 6.2 arithmetic at the worst spot
`L = 399`, `u = 3`; [D] the score witness at `L = 3` with a sign-correct
log bracket, and the exact reversal of the audited bracket at `x = 1/2`;
[E] the `S_a` spectrum rounding at `a = 221`; [F] the diagonal boundary
`L = 19`; [G] the per-letter operation counts; [H] the repaired `e` and
`ln 2` checks (including that the old `1/40000` tail is false).

Recorded output 2026-12-12 (the `[ok]` lines are summarized above; tail):

```
[ok] D: KL(q_S||q_g) lies in (0, 10^-6) (exact, sign-correct bracket)
[ok] D: mean score gap lies in (0, 1/8) (exact, sign-correct bracket)
[info] D: KL in [3.971596e-08, 3.971596e-08]; score gap in [2.666922e-04, 2.666922e-04]
[ok] D: the audited bracket at x=1/2 is reversed: -l2lo > -l2hi (exact)
[ok] D: the sign-corrected bracket at x=1/2 is ordered (exact)
[ok] E: the 32 boundary windows occur once in both words (exact)
[ok] G: instrumented all-letter shared 19500 < 115320/3 (exact)
[ok] H: the old tail claim (9/8)/8! < 1/40000 is false (exact)
[ok] H: ln2 > 2/3 via the atanh partial sum (exact)
OK: 59 full-read-bl-certificate-audit checks passed
```

The computations are evidence for the finite instances; the all-parameter
statements are the proofs and imports cited.

## Limitations

- The audit is by reading and re-derivation; the dense, short-read,
  pairwise, bl-gap, blocks and composition statements are imported at their
  audited scopes, not re-proved.
- The finite checks are evidence for the instances only.
- No Lean, no manuscript, no other noise rate, and no claim about
  milestone 2 completion or a general lower bound.

## Ledger

- **Question.** Independent audit of the `B = L` certificate note at
  `eb9e9fb2`: the global-guard repairs, `(P-sound)` of `X10'` via `G*` with
  absolute `C0 = 2^42` and no hidden `L`/`B`/`h` dependence, the per-truth TV
  separation and the non-transfer of the Definition-3.1 coupling, the
  `G*` completeness obstruction, the claimed `(GUARD_BL)` equivalence and
  its `L < 400` proof, the verifier, and merge safety.
- **Result.** PASS with repairs. The dense soundness import is valid at
  every `n` by abstention, with absolute `C0 = 2^42` and no hidden
  dependence. The TV separation holds (affinity bound). Proposition 3.4 is
  a correct negative statement about `G*` only. Proposition 6.1(a) is
  correct but justifies `C_G` by the wrong `X5(3)` side; 6.1(b) has a
  fixed-candidate gap for the data-dependent candidate. Theorem 6.2 holds
  for `L < 400`. The verifier runs (37 checks) but its block D log bracket
  is reversed below 1; the claims survive a corrected bracket. The
  global-guard repairs match the audit list, with the row-mean scope still
  incomplete in two prose spots. Merge into `acea661d` is clean with no
  merge commits.
- **Epistemic class.** Independent audit by reading and re-derivation plus
  exact finite computation (59 checks in
  `verify_506_full_read_bl_certificate_audit.py`, all `Fraction`/integer,
  no Monte Carlo). No Lean, no new lower bound, no milestone claim.
- **Assumptions.** `#506` scope lock; exactly `eps = 1/20`; Definition
  P/V with the `N*` comparator knowing `B` not `h`; the context notes at
  their audited statements; standard Markov/Hoeffding/Bretagnolle-Huber
  inequalities as stated.
- **Evidence.** This note's §§1-8; the audited note and verifier at
  `eb9e9fb2`; the repair commit `d5986234`; the audited global-guard
  verifier rerun (55 checks); my verifier's 59 exact checks; the
  merge-tree run on `acea661d`.
- **Failed approaches.** In the audited note: deriving an upper bound on
  `N*` from the `X5(3)` lower side; treating a fixed-candidate guard as
  sound for a data-dependent candidate; relying on a reversed `ln` bracket.
  In this audit: taking the block-D bracket at face value (it is reversed);
  reading Theorem 7.1's `C0` as uniform for all `L`.
- **Recommended next packet.** (i) Apply the repairs: the two row-mean
  prose spots, the `X5(3)` direction, the fixed-candidate/uniform guard
  gap in Proposition 6.1(b), the block-D bracket, the `L < 400` clause in
  Theorem 7.1, Lemma B's cost scope and the tie handling in Lemma 3.2.
  (ii) A uniform-in-candidate `(G-sound)` (or a composition with
  independent read splits) would give the claimed equivalence. (iii) The
  `(P-complete)` half of `X10'` remains the open `O(nL)` decoder problem;
  `G*` provably cannot supply it at the `B = L` scale.
- **Branch and commit.** `research/506-s49-blcaudit-20261212`, based on
  `origin/optimal-noisy` at `acea661d`; this note and
  `verify_506_full_read_bl_certificate_audit.py` are committed on it
  (signed). The audited branch `research/506-s49-blcert-20261212` at
  `eb9e9fb2` was not edited.
