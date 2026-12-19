# X10 O7 qpair audit: the m0 repair is complete, the pair structure and the mean-shift barrier stand, the maximal-witness reduction is narrowed

Status: **independent audit; PASS with repairs R-O7PQ-1--R-O7PQ-5
(2026-12-19).** Audit of [x10-o7-qpair-506.md](x10-o7-qpair-506.md) at
`origin/research/506-s50-o7qpair-20261219` (`a3f514ac`), on branch
`research/506-s50-o7pairaudit-20261219` based on that branch with
`origin/optimal-noisy` merged. I did not write the target; every claim below
was re-derived or recomputed from scratch. Exactly `epsilon = 1/20`; no
Lean. O7 stays **OPEN**; E27 keeps its label; milestone 2 is not complete.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`).

Read first on `origin/optimal-noisy`, in repaired form only: the scope lock;
the O7 and E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-tq-506.md](x10-o7-tq-506.md) with
[x10-o7-tq-506-review.md](x10-o7-tq-506-review.md) (R-O7TQ-4--8);
[x10-o7-m0-506.md](x10-o7-m0-506.md) with
[x10-o7-m0-506-review.md](x10-o7-m0-506-review.md) (R-O7M0-1--7);
[x10-o7-quant-506.md](x10-o7-quant-506.md) with
[x10-o7-quant-506-review.md](x10-o7-quant-506-review.md) (R-O7Q-1--7);
[x10-o7-w-506.md](x10-o7-w-506.md) with
[x10-o7-w-506-review.md](x10-o7-w-506-review.md) and
[x10-o7-wfix-506-review.md](x10-o7-wfix-506-review.md) (R-O7W-1--7,
R-O7WF-1--3); [x10-o7-sparse-506.md](x10-o7-sparse-506.md) with
[x10-o7-sparse-506-review.md](x10-o7-sparse-506-review.md)
(R-O7SP-1--10); and [lemmaw-llt-506.md](lemmaw-llt-506.md),
[lemmaw-saddle-506.md](lemmaw-saddle-506.md),
[lemmaw-multi-506.md](lemmaw-multi-506.md),
[lemmaw-near-506.md](lemmaw-near-506.md) with their reviews.

## Summary of verdicts

| # | Item | Verdict |
|---|------|---------|
| 1 | The m0 repair (R-O7M0-8) in every place | **PASS** |
| 2 | The pair structure | **PASS** |
| 3 | The maximal-witness reduction | **PASS with repairs** (R-O7PQ-1, R-O7PQ-2, R-O7PQ-3) |
| 4 | The mean-shift Chebyshev barrier | **PASS** |
| 5 | The failed approach: recorded, not used | **PASS with repairs** (R-O7PQ-4) |
| 6 | Scope | **PASS** |
| 7 | The packet verifier | **PASS with repairs** (R-O7PQ-5) |
| 8 | The gap-map update | **PASS with repairs** (AUDIT-STATUS added) |

## 0. Provenance and tools

The target is `a3f514ac`, the merge of `origin/optimal-noisy` (`ca2daa78`)
into the qpair line (`d810957e`, the qpair note, verifier and gap-map
update); `origin/optimal-noisy` is thus already merged. The working tree
was clean.

My independent verifier [verify_506_x10_o7_qpair_audit.py](verify_506_x10_o7_qpair_audit.py)
shares no code with the target verifier or with any other 506 verifier. It
uses the standard library only, integers and `Fraction`s only, no randomness
and no floating point in any decision. It recomputes:

- the pair structure by direct circular window counting (`L = 2..40`);
- the quantile definitions at atoms and the maximal-witness logic, with an
  exact counterexample to Lemma 3.1's joint conclusion and the `K = 20` toy;
- the per-read moments by a **full read-law route**: the exact coefficients
  of `(19+z)^{L-d}(1+59z)^d` from the ODE recurrence
  `19(k+1) q_{k+1} = (L+1120d-1122k) q_k + 59(L-k+1) q_{k-1}` (with
  `q_0 = 19^{L-d}`), then `E[z]` and `E[z^2]` by summing the complete law
  (this is a different route from the target's PGF identities, which are
  checked against it as a separate claim);
- the whole barrier scan `L = 4..600`;
- the mean shift and the `L = 4` barrier;
- spot certificates of the surviving Theorem M0-6 at `L = 40000, 46000`
  (more with `--long`).

`python3 docs/research/verify_506_x10_o7_qpair_audit.py` prints
`OK (973960 exact checks)` in about 35 s at 15 MB peak RSS; it also runs
under `ulimit -v 1500000`. `--long` adds `L = 40025, 40026, 41000, 44500`
to the M0-6 spot check and the exact failures at `39000, 47000`; it prints
`OK (973986 exact checks)`.

## 1. Item 1: the m0 repair -- PASS

R-O7M0-8 is present and in force in [x10-o7-m0-506.md](x10-o7-m0-506.md) at
every place the packet names, and I checked each one by reading it:

- **Status (lines 3-8):** "Corollary M0-7 is withdrawn in R-O7M0-8 (qpair
  packet, 2026-12-19) after the Theorem Q refutation"; the note "does not
  decide `(M0)` for any `L`".
- **Section 0 (lines 56-72):** "The further conclusion `(M0)`/`(6.1)` is
  **withdrawn**"; "What stands in this note is `(M1)` itself (Theorem M0-6)";
  "`(M0)` is ... not derived here".
- **Corollary M0-7 (lines 132-142):** relabelled "WITHDRAWN; not
  established", with the statement kept as a *claimed* statement and the
  exact reason (Theorem Q's general form refuted at the marginal step, pair
  form open); "The statement is not refuted either: `(6.1)` on
  `[40000,46000]` is **open**."
- **The former proof (lines 296-304):** now a "Remark (Corollary M0-7 is
  withdrawn; R-O7M0-8)" saying the route through Theorem Q is invalid; the
  inert-upper-side fact is kept as independent.
- **Section 4 (lines 348-361):** the "decided negatively" sentence is
  "withdrawn with M0-7"; Theorem P stays conditional at `L >= 73000`;
  `(6.1)` on the interval is open.
- **The ledger (lines 436-468):** "`(M0)` and `not (6.1)` are **withdrawn**";
  the open list contains `(M0)` for every `L` including `[40000,46000]`; the
  epistemic class says "Withdrawn: Corollary M0-7 (not established)".
- **The import sentence (lines 170-174):** Theorem Q is "**Withdrawn as an
  import** ... it is not used below."

Nothing else in the repository displays M0-7 as established: `grep -rn
'Corollary M0-7' docs/` finds only the m0 note, its review, the tq note and
review, the qpair note and the gap map, all in withdrawal language except
one place: the body of the `o7m0` gap-map paragraph (line 5918) still says
"`(6.1)` is false at the pair there ... hence by Theorem Q no `(6.1)`-box
exists and `(M0)` ... holds there". That paragraph is a historical packet
summary; it is followed by its own AUDIT-STATUS (line 5920) and by the tq
AUDIT-STATUS (line 5926), which explicitly records the withdrawal, and by
mine now. Under the repository's convention (paragraphs are not rewritten;
audit statuses are appended) nothing presents it as current. The target
itself only claims that the *note's* status, §0, corollary, former proof,
Section 4 and ledger are repaired, which is accurate.

The standing claim was spot-checked independently: my verifier re-derives
`G_d = P_d(K+1)/P_0(K+1) = R_d/3^d` and the repaired certificate
`333 s^2 n_L T_L Gmin >= 212`, `(1+(120/L)(103/100)n_L T_L)((102/100)s+1/1000)
< 3/8` at `L = 40000` and `46000` (and, with `--long`, at `40025, 40026,
41000, 44500`, with the exact failures at `39000, 47000`). So Theorem M0-6's
computation is real and the repair withdrew only the part that depended on
Theorem Q.

## 2. Item 2: the pair structure -- PASS

`S_L = A^{L+5}C` (`h = L+6`) and `g_L = A^{L+12} C A^{L-2} C`
(`m = 2L+12`), so `m = 2h` exactly (`2(L+6) = 2L+12`).

My verifier enumerates all circular width-`L` windows of both truths for
every `L = 2..40` and confirms, for every `L`:

- `T(S) = {A^L} u {w_j : 0 <= j <= L-1}` with `w_j = A^j C A^{L-1-j}`, and
  `T(g) = T(S) u {C A^{L-2} C}` with exactly that one extra window;
- `D_{A^L}(S) = 6`, `D_{w_j}(S) = 1` (all `j`);
  `D_{A^L}(g) = 13`, `D_{w_j}(g) = 2` for `1 <= j <= L-2`,
  `D_{w_0}(g) = D_{w_{L-1}}(g) = 1`, `D_{C A^{L-2} C}(g) = 1`;
- the start-distance profiles at `A^L` are `(6,L)/(L+6)` for `S` and
  `(13,2L-2,1)/(2L+12)` for `g`, directly from the truth strings;
- `p_g - p_S = +1/m` at `A^L`, `0` at every middle `w_j`
  (`1 <= j <= L-2`), `-1/m` at `w_0` and `w_{L-1}`, and `p_S = 0`,
  `p_g = 1/m` at `C A^{L-2} C`.

The `L = 2` edge case (no middle windows, `C A^{L-2} C = CC`) is included and
passes. The note's count identities and the displayed profile are exact.

## 3. Item 3: the maximal-witness reduction -- PASS with repairs

What is correct:

- **Quantiles at atoms.** `u_g(w,b) = max{ell : Pr_g[A(w) >= ell] >= b}` is
  well defined: the tail is nonincreasing and left-continuous in `ell`, so
  the set is a down-set closed under limits from below and its supremum is
  attained; the maximum is an atom value (or the left end of the gap above
  the largest atom, where the tail is `0 < b`). My verifier checks the
  atom-boundary instance `X = {0: 7/8, -1: 1/8}`: the maximum is `0`, not
  `1`, and its tail is exactly `7/8`.
- **The box-to-`S`-side step (Lemma 3.2).** With the upper box side inert,
  `{A in I} = {A >= ell}` for `ell_w = p_g(w)-tau_w`, and since
  `ell*_w >= ell_w` coordinatewise, `Pr_S[A >= ell*] <= Pr_S[A >= ell]
  <= 1/8`. Correct.
- **Lemma 3.3.** From `Pr_S[A(w) >= ell_w] <= 1/8` and
  `Pr_g[A(w) >= ell_w] >= 7/8`, the marginal gap is `>= 3/4`, and the
  smoothing inequality (R-O7W-5, imported audited) gives
  `sup_t |F_g-F_S| <= E[Psi]` for every coupling, so `E[Psi] >= 3/8`.
  Correct at its scope.
- **The sufficient direction.** (MW) plus a box and (M1) is a contradiction:
  box => `Pr_S[A >= ell*] <= 1/8` (Lemma 3.2) => some marginal
  `S`-tail `<= 1/8` (MW) => `E[Psi] >= 3/8` for every coupling (Lemma 3.3),
  contradicting (M1). Correct.

What is not established (repairs):

- **R-O7PQ-1: Lemma 3.1's joint conclusion.** The lemma claims
  `Pr_g[A >= ell*] >= 7/8`. The proof proves it only for each *marginal*:
  `Pr_g[A(w) >= ell*_w] >= 7/8`. A coordinatewise down-set need not contain
  its coordinatewise supremum, so the joint claim does not follow. It is
  false for general laws: for `P = {(0,0): 3/4, (1,-1): 1/8, (-1,1): 1/8}`
  the marginals give `ell* = (0,0)`, `Pr[A >= (-1,-1)] = 1 >= 7/8` but
  `Pr[A >= (0,0)] = 3/4 < 7/8` (my verifier [B]). The same argument is what
  the §0 sentence "raising a threshold keeps `Pr_g >= 7/8`" needs (raising
  a threshold lowers the joint tail); it is correct only per coordinate.
  The lemma statement and proof are narrowed accordingly. Lemma 3.2 does
  not use the joint conclusion, so the reduction's core is unaffected.
- **R-O7PQ-2: the direction of the equivalence.** The note says "(MW) is
  exactly ..." and "if (MW) fails at some `(L,n)` where `(M1)` holds, the
  pair form is refuted". The correct relations are: (MW) is *sufficient*
  for the pair form; a box witness together with (M1) refutes the pair
  form, and then (MW) necessarily fails (Lemma 3.2 gives the antecedent,
  and Lemma 3.3 forces every `S`-marginal at `ell*` above `1/8`); but (MW)
  failure alone gives neither a box nor a contradiction with (M1). The
  reverse half of the displayed "iff" is trivial (`Pr_S[A >= ell*]` is at
  most every marginal), so the content is (MW), and it is not proved
  equivalent to the pair form. §0, Theorem 3.4 and §6 are narrowed.
- **R-O7PQ-3: the `K = 20` toy.** With `X = {1..10: 7/80, -77/2: 1/8}`,
  `ell*_w = u_g(w,7/8) = 1` at every coordinate, the joint `S`-tail at
  `ell*` is `7/8` (so the antecedent of (MW) is false: the toy does not
  violate (MW)), and every `S`-marginal at `ell*` is `7/8`. What the toy
  does show is negative dependence at the box's own lower side `-10`: all
  `S`-marginals there are `7/8` while the box has `S`-mass `0` (the upper
  side binds). The note's sentence "the toy violates (MW)" and the
  Theorem 3.4 claim that the toy shows (MW) is not a consequence of the
  box conditions are corrected.

Observation (inherited, not a repair of this target): the *joint*
`u_g(7/8)` of [x10-o7-sparse-506.md](x10-o7-sparse-506.md) Lemma 3 is a
`max` over a down-set that need not have a greatest element (the same
`x+y <= 1` obstruction as above; R-O7SP-10 handled only `v_S`). The
per-coordinate quantiles used by (MW) are always attained, so the qpair's
reduction is unaffected, but the displayed exact missing statement in §6
(the one with the joint `u_g(7/8)`) inherits the convention issue.

## 4. Item 4: the mean-shift barrier -- PASS

I recomputed the whole scan independently by the full read-law route
(Section 0 of this review), not with the PGF identities. At `n = n_L`:

- `L = 4`: the barrier is
  `111371084562971693988165573657179952042928606241951871 /
  111386453295598674314262864886861025316570136576000000`
  `= 0.99986... >= 3/8` (exactly the target's pinned value);
- `L = 398` (exception): the barrier is exactly `0` (a Chebyshev factor
  clamps);
- `L = 420`, `421`: both below `3/8` (exceptions); `419` and `422` are
  above;
- `L = 465`: below `3/8` (exception, and the audited `(6.1)` failure);
- `L = 600`: at least `3/8`.

The exact scan over `L = 4..600` gives exactly
`(398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553, 554, 575, 576)`
as the values with barrier `< 3/8`: fourteen exceptions and `597-14 = 583`
values where the barrier is `>= 3/8`. Hence `(M1)` (which asks for
`E[Psi] < 3/8`) fails at those 583 values, and no refutation of the pair
form is available there. Thirteen exceptions (`398, 420, 421, 443, 487,
509, 510, 531, 532, 553, 554, 575, 576`) lie in the audited positive range
`[4,464] u [466,600]`; `465` is the audited failure. The Gaussian
comparison at the exceptions is labelled "computed float, evidence only"
(§0, §6 and the ledger) and is used in no proof; I did not treat it as
evidence of anything beyond that.

The barrier formula itself is Lemma 4.1: `|Z-Z'| >= D - |Z-EZ| - |Z'-EZ'|`,
Chebyshev on both deviations, and the window `[EZ-D/4, EZ+D/4]` of length
`D/2` for `Psi_Z(D/2)`. Re-derived by hand; correct, including the two
clamps and the monotonicity of `Psi_Z`.

## 5. Item 5: the failed approach -- PASS with repairs

The record is accurate in its substance:

- The variance-only comparison indeed ignores the mean shift: the exact pin
  is `D^2/(n Var_g) = 7243443584398155547561164800/20411101865638313412719`,
  and my verifier confirms `595^2 < D^2/(n Var_g) < 596^2`, i.e.
  `D/sigma_g = 595.7...`; the note's "> 547" (§5) and "about 596" (§0) are
  both correct ("about 596" is the rounding of `595.7`).
- The exact `L = 4` barrier is `0.9998...` (pinned above), which contradicts
  the intermediate `0.044...` bound, and is itself `> 3/8`.
- The approach is recorded and not used: Theorem 4.3 and Corollary 4.4 use
  only Lemma 4.1 and the exact moments; Berry-Esseen and the quantile
  coupling appear only in §5 and in the ledger's "failed approaches".

Repair **R-O7PQ-4**: §5 said "the full `Z` has lattice span `59^{-(K+1)}`".
That is false. `Z = sum_j (-1)^j 59^{-j} N_j` with `j` up to `L-K-1` has span
`59^{-(L-K_L-1)}` (at `L = 4`: `59^{-3}`), which is also what R-O7W-5 of
[x10-o7-w-506.md](x10-o7-w-506.md) states; the target's sentence
contradicted a merged audited statement. The reason for the invalidity of
the unit-coordinate lattice step is unchanged and is not the span: the
`floor(delta)+1` count is the conditional count for `N_0` given
`(N_j)_{j>=1}` (Lemma M0-1), not a count for the full `Z`.

## 6. Item 6: scope -- PASS

O7 stays **OPEN** (Status, §6, ledger); E27 keeps its label (same places);
no leaf is upgraded or downgraded; milestone 2 is explicitly not claimed
complete; exactly `epsilon = 1/20` throughout and no other noise rate is
considered. The target is Markdown plus a Python verifier: no Lean file is
touched, and no `axiom`, `sorry` or `admit` is introduced (checked by
searching the new files). No merged statement is contradicted after
R-O7PQ-4: the one contradiction I found (the lattice span against R-O7W-5)
is corrected. No claim removed by an earlier audit is reintroduced:
Theorem P stays conditional (R-O7W-2), the circulant reduction is not
reused (R-O7W-6), `(JATOM)` is not used in the qpair, `(H-cov)` is not
used, and the exact range `[4,464] u [466,600]` with the failure at `465` is
imported as audited.

## 7. Item 7: the packet verifier -- PASS with repairs

[Rerun] `python3 docs/research/verify_506_x10_o7_qpair.py` prints
`OK (74 exact checks)` in 27.0 s (note: about 27 s) at 14.5 MB peak RSS
(note: 13.5 MB); it also runs under `ulimit -v 1500000`. The checks are
exact integers and `Fraction`s, fatal, deterministic, with no floating
point in any decision. There is no substring testing: the verifier parses no
text at all; every pinned value is computed and compared as an exact
rational.

[Mutation test] I applied 17 further mutations to copies of it, each
present exactly once, beyond its built-in mutations. **Killed (9):**
`n_L` with `B+2`; the first `16 -> 8`; dropping `V'`; dropping `398` from
`EXCEPTIONS`; `P_d`'s `59^a -> 58^a`; the `59/60 -> 58/60` convolution;
flipping the optimistic `[G]` mutation check; the `[H]` clamped toy `== 0 ->
== 1`; `[C] E_S z exact pin -> < 0`. **Survived (8), all statement-level
weakenings or removals:**
`[E] bound >= 3/8 -> >= 1/2` (the value is `0.9998...`),
`[D] ratio2 > 300000 -> > 1000`, `[F] tuple == EXCEPTIONS -> subset`,
`[B] q_S exact pin dropped` (keeping only `q_S <= 1/2`), removing `[A]`'s
direct-profile check, `[A] n_L == 14720000 -> > 0`,
`[D] D exact pin -> > 0`, `[F] b600 >= 3/8 -> >= 0`.

So the verifier is non-vacuous on its code (every mutation of a computed
value that I tried is caught, and the built-in ones are too), but individual
pins have slack: several exact values are asserted only once, so weakening
that one assertion is not caught elsewhere. This is the same pattern the
earlier O7 audits recorded (R-O7M0-7, R-O7TQ item 7) and does not contradict
the note's claim that the verifier is exact and non-random.

Repair **R-O7PQ-5**: the verifier's docstring said "the ten pinned
EXCEPTIONS"; the tuple has fourteen. Corrected; no check changes and the
count stays `74`.

## 8. Item 8: the gap-map update -- PASS with repairs

The new O7 paragraph (line 5929) is labelled "unaudited" and upgrades no
label. Its statements about the m0 repair, the pair structure, the barrier,
the exception tuple, the 583 values, the thirteen exceptions, `465`, the
pair form staying OPEN, O7 staying OPEN and E27 keeping its label are
accurate. Its one overstatement is the same as the note's: "the pair form
is exactly `Pr_S[...] <= 1/8 => min_w ...`", which R-O7PQ-2 narrows to
"is implied by". An AUDIT-STATUS with this audit's verdict is added below
it (the paragraph itself is left as the historical packet summary, per the
repository convention).

## Repairs (R-O7PQ-n)

All applied in [x10-o7-qpair-506.md](x10-o7-qpair-506.md) (and R-O7PQ-5 in
[verify_506_x10_o7_qpair.py](verify_506_x10_o7_qpair.py)) on this audit
branch, each with a dated repair note in §8 of the note.

**R-O7PQ-1 (dated 2026-12-19).** Narrow Lemma 3.1: the joint conclusion
`Pr_g[A >= ell*] >= 7/8` is not established (only the per-coordinate
marginal tails are), and its proof only gives the marginal statement. The
exact two-coordinate counterexample is `(0,0): 3/4, (1,-1): 1/8,
(-1,1): 1/8`. Also narrow the §0 sentence "raising a threshold keeps
`Pr_g >= 7/8`" to the marginal reading. Lemma 3.2 and the sufficient
direction of Theorem 3.4 are unaffected.

**R-O7PQ-2 (dated 2026-12-19).** Narrow "the pair form is exactly (MW)" and
the Theorem 3.4 sentence "if (MW) fails ... the pair form is refuted":
(MW) is sufficient; a box witness with (M1) refutes the pair form and
implies (MW) failure; (MW) failure alone does not refute it. §0, Theorem
3.4, its proof, §6 and the ledger are repaired.

**R-O7PQ-3 (dated 2026-12-19).** Correct the `K = 20` toy claim: at
`ell*_w = 1` the toy has joint `S`-tail `7/8`, so it does not violate (MW);
it shows negative dependence at the box's own lower side `-10` (all
`S`-marginals `7/8`, box `S`-mass `0`).

**R-O7PQ-4 (dated 2026-12-19).** Correct §5's lattice span
`59^{-(K+1)}` to `59^{-(L-K_L-1)}` (R-O7W-5). The invalidity of the
unit-coordinate lattice step is that the `floor(delta)+1` count is the
conditional `N_0` count, not a full-`Z` count.

**R-O7PQ-5 (dated 2026-12-19).** Correct the packet verifier's docstring
"ten pinned EXCEPTIONS" to "fourteen"; no check changes.

## Independent verification

- `python3 docs/research/verify_506_x10_o7_qpair_audit.py`:
  `OK (973960 exact checks)`, about 35 s, 15 MB peak, no shared code, exact
  integers and `Fraction`s only, no floating point in any decision, also
  under `ulimit -v 1500000`; `--long`: `OK (973986 exact checks)`.
- `python3 docs/research/verify_506_x10_o7_qpair.py`:
  `OK (74 exact checks)`, rerun, 27.0 s, 14.5 MB.
- `python3 docs/research/verify_506_m2_gap_map.py`: OK after the
  AUDIT-STATUS.
- `python3 scripts/check-research-docs.py`: passes.

## Scope

Exactly `epsilon = 1/20` throughout. No new axiom, `sorry` or `admit`. No
claim removed by an earlier audit is reintroduced. O7 stays **OPEN**; E27
keeps its label; no leaf upgraded; milestone 2 not claimed complete.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O7PQ-1--R-O7PQ-5** (applied on this audit branch); the m0 repair is complete, the pair structure and the exact mean-shift barrier are independently reproduced, the maximal-witness reduction is narrowed to what is proved, and O7 stays **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`.
