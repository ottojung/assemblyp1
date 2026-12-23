# Independent audit of the `B > L` slice-half packet: the exact reduction, the length-cap narrowing, the guard necessity and the O5 remainder (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4/E22 and O5/E23)

Status: **independent audit, not the author's note. Overall verdict:
PASS with repairs R-O4BS-1--R-O4BS-4 (applied on this audit branch); every
packet item passes after the repairs, and O4, E22 and O5 stay OPEN.** I did
not write the audited note and I did not reuse its verifier code. Not
Lean-checked; no milestone completion; no general lower bound. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.

Audited material: [x10-o4-bslice-506.md](x10-o4-bslice-506.md) and
[verify_506_x10_o4_bslice.py](verify_506_x10_o4_bslice.py) at
`origin/research/506-s50-o4bslice-20261222`, tip `90a6eaf3` (signed commits
`4d39fe88` and `90a6eaf3`), read on this audit branch
`research/506-s50-o4bsliceaudit-20261222` after merging
`origin/optimal-noisy` (`4e6eebca`; already an ancestor of the audited tip).

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2: exactly `eps = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads; the estimator gets
neither `h` nor `B`; `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).

Companion verifier of this audit:
[verify_506_x10_o4_bslice_audit.py](verify_506_x10_o4_bslice_audit.py)
(written from the definitions, sharing no code with the packet verifier;
standard library and `fractions.Fraction` only; exact integers and rationals;
rigorous rational brackets for `ln 2` and square roots; no randomness; no
floating point in any decision; `2817` exact checks default and `6663` with
`--mutations`, both totals pinned; about `0.24` s and `16` MB peak RSS).

Labels: **PASS**, **PASS with repairs**, **FAIL** are verdicts on the audited
note's items; **proved here** is re-derived in this audit; **imported
audited** is a named note with an independent audit at that scope;
**verified finite** is exact bounded computation, evidence for the listed
instances only; **finding** is a non-blocking audit observation; **open** is
unchanged from the source notes.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The `B > L` slice statement: exact statement of what `(P-sound)` needs there (uniform in `B`), the line-by-line proof, the exact constants | **PASS** |
| 2 | The length-cap narrowing in `90a6eaf3`: exactly what was narrowed, and that it is a narrowing, not a weakening of a proved claim | **PASS with repair R-O4BS-2** (the narrowing is sound; three summaries still carried the pre-narrowing form) |
| 3 | The exact obstruction, with exact values at the failing instance | **PASS** |
| 4 | Every exact computation: rerun the packet verifier, recompute a meaningful part independently | **PASS with repair R-O4BS-1** (the `[B]` anchor-admission formula and window multiset were wrong at every displayed `L`) |
| 5 | Imports at their audited scopes in repaired form; no claim removed by an earlier audit reintroduced | **PASS with repair R-O4BS-3** (`N*` monotonicity is `X5(1)`, not `(I-PV)`) |
| 6 | The failed approaches are recorded, not used | **PASS** |
| 7 | Scope: O4 OPEN, E22 OPEN, O5 OPEN where crossed, `(Info-Upper)` a conjecture, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/sorry/admit | **PASS** |
| 8 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; at least 10 further mutations | **PASS with repair R-O4BS-4 and findings V-O4BS-1--V-O4BS-4**; the further mutations are in the audit verifier |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair R-O4BS-2** |

Summary: the central mathematical claim of the note, Theorem 2.1, is correct
as narrowed, and every imported statement is used at an audited scope in its
repaired form. The one substantive numerical error is in the small-scale
anchor-admission display of Section 6 `[B]` (not load-bearing for any theorem,
but wrong as written); the remaining repairs are the length-cap alignment of
summaries and one citation. Nothing is upgraded: O4, E22 and O5 stay OPEN.

## 1. What I read, and my method

I read the audited note and verifier in full; the scope lock; the O4, O5 and
E22/E23 entries of [m2-gap-map-506.md](m2-gap-map-506.md) (including their
`AUDIT-STATUS` paragraphs); and the merged sources of every import at their
repaired scopes: [composition3-promise-506.md](composition3-promise-506.md)
Sections 1-3 (`C_506`, `N*`, Definition P/V, `X2'`, `X5`),
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) with
[full-read-bl-guard-long-audit-506.md](full-read-bl-guard-long-audit-506.md)
(R-1--R-3, V-1--V-2) and
[full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) with its
audit, [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
with [full-read-bl-anchor-soundness-audit-506.md](full-read-bl-anchor-soundness-audit-506.md)
(findings N1--N6, all non-blocking), [x10-o4-hguard-506.md](x10-o4-hguard-506.md)
with [x10-o4-hguard-review-506.md](x10-o4-hguard-review-506.md) (R1--R2),
[x10-o5-fs-506.md](x10-o5-fs-506.md) with
[x10-o5-fs-506-review.md](x10-o5-fs-506-review.md) (R-O5F-1--R-O5F-8), and the
O5 record it builds on: res8 (R-O5R8-1--7), res9 (R-O5R9-1--9), res10
(R-O5R10-1--3), res11 (R-O5R11-1--2), res12 (R-O5R12-1--2), res14
(R-O5R14-1), far2 (R-O5F2-1--3). I also read the verdict paragraphs of the
reviews of the O4 notes named in the packet: complete (R-O4CP-1--3), var
(R-O4V-1--5), range (R-O4RG-1--6), e1 (R-O4E1-1--8), whole (R-O4WH-1--8),
adm (R-O4A-1--6), next (R1--R4, in particular R2--R3), pcomp (R-O4PC-1--10).

My verifier does not import or share code with the packet's. It re-derives
the constants from first principles (its own `ln 2` bracket from
`ln 2 = 2 atanh(1/5) + 2 atanh(1/7)`, its own integer square-root brackets),
computes the witness mechanism by direct deletion enumeration rather than the
packet's read-start average, validates its singleton-fibre criterion
exhaustively on binary words, checks the O5 box independently of the packet's
`[C]`, parses the note's statements with regular expressions whose captured
values are re-checked (no whole-sentence substring pins), and applies `22`
further mutations, each required to be rejected.

## 2. Item 1 - the `B > L` slice statement, the proof, the constants: PASS

**The statement, exactly.** The note's first Result bullet and Section 1 quote
Definition P of [composition3-promise-506.md](composition3-promise-506.md)
§3.2: one absolute constant `C_0 >= 1`, one branch `out_q`, and for every
`L >= 2`, `B >= L`, `S in C_506` with `|S| <= B`, integer `u >= 3` and
`n >= C_0 N*(B,L,2^-u)`,

```
Pr[ out_q returns a verified (g,C) with g not a rotation of S ] <= 2^-u .
```

This is verbatim the `(P-sound)` clause, and the uniformity in `B` is exactly
the statement that the same `C_0` serves every `B >= L` (the constant is not
allowed to depend on `B`, `L`, `h` or `delta`). The note's remark that the
`h = L` instance at `B > L` is weaker than at `B = L` is `X5(1)` (`N*`
nondecreasing in `B`), which I verified is the right citation (see R-O4BS-3).

**The proof, line by line.** Theorem 2.1: `(1) => (2)` is the `B = L`
instance. `(2) => (1)`: fix `B >= L`, `S in C_506(B)`, `u >= 3`,
`n >= C_0 N*(B,L,2^-u)` and the wrong-verified-output event `W`.
- `h = |S| = L`: `N*(B,L,2^-u) >= N*(L,L,2^-u)` by `X5(1)`, so `n` meets the
  slice scale and `(2)` gives `Pr[W] <= 2^-u`. Correct: `(2)` quantifies over
  every `S in C_506` with `|S| <= L`, which is exactly `h = L`.
- `h > L`: a verified output has `|g| = L < h` (the length cap), so `g` is not
  a rotation of `S`; and the verifier implies `Psi_long_{u+3}` acceptance, so
  `W` is contained in `E_guard = {exists length-L g : Psi_long_{u+3} accepts g}`.
  By `X2'(c)` at `s' = 3`, `N*(B,L,2^{-(u+3)}) <= 5^2 N*(B,L,2^-u)`, hence
  `n >= 2^200 N*(B,L,2^{-(u+3)})` from `C_0 >= 25 * 2^200`, and `(I-GUARD-S)`
  at `v = u+3` gives `Pr[E_guard] <= 2^{-(u+3)} <= 2^-u`. Correct at every
  step: `v >= 6 >= 3`, the guard quantifies over `S in C_506` with `|S| <= B`
  and `h > L`, and the shift factor is exactly `5^{ceil(3/2)} = 25`.
- The general-`delta` form: `n >= C_0 N*(B,L,delta)` with `C_0 >= 2^205` is
  directly the hypothesis of the general `(GUARD)` clause, and the `h = L`
  case uses monotonicity at `delta`. Correct, with the same caveat that
  Definition P is stated at `2^-u` and the general-`delta` version is a
  standard conversion (the note's "delta = 2^-u unless stated otherwise").

**The exact constants.** `25 * 2^200 < 2^205` (`25 < 32`),
`2^205 // 25 >= 2^200`, `5^{ceil(3/2)} = 25`; all checked exactly in the audit
verifier. The guard's own constants are `(2^29, 2^200)` integer-`u` and
`2^205` general-`delta` at its audited scope.

**What the equivalence does not say.** It is an equivalence of clauses, not a
proof of either; clause 2 is O5, which is open. It says nothing about
`(P-complete)`. The note states both; correct.

## 3. Item 2 - the length-cap narrowing in `90a6eaf3`: PASS with R-O4BS-2

**What was narrowed.** `90a6eaf3` changes only the note and its verifier. In
Theorem 2.1 it replaces the hypothesis "`q` is a branch whose verified output
implies `Psi_long_{u+3}` acceptance of the same `g`" by "`q` is a branch whose
verified output has `|g| = L` and implies `Psi_long_{u+3}` acceptance of the
same `g`"; Remark 2.2 gains the paragraph "The length cap `|g| = L` is the
standard tag cap of the slice branches (it is what makes a guarded output at
`h > L` automatically wrong)"; the verifier's two statement pins are
regenerated. Nothing else changed: the conclusion (`iff`), the constants
(`25 * 2^200`, `2^205`) and the rest of the note are identical.

**Is it a narrowing?** Yes. It adds a hypothesis and keeps the conclusion
exactly: the set of branches to which the theorem applies shrinks, and the
statement about each of them is unchanged. It is not a weakening of a proved
claim: the pre-change proof step "a verified output `(g,C)` has `|g| = L < h`"
is not justified by the shared verifier envelope alone (`L <= |g| <= n+L+1`),
so the pre-change universal statement was not proved; the narrowed statement
is the one the proof actually establishes. The direction `(2) => (1)` for
`h > L` genuinely needs the cap, because without it a verified `(g,C)` with
`|g| != L` is not an element of `E_guard`. Verdict: a sound narrowing.

**What still lagged.** Three summaries still stated the pre-narrowing form:
the status line ("for every branch whose verified output passes ..."), the
ledger Result ("For any branch whose verified output passes
`Psi_long_{u+3}` ..."), and the O4 gap-map paragraph ("for a branch whose
verified output passes `Psi_long_{u+3}` ..."). The first two are repaired in
the note (R-O4BS-2); the gap-map paragraph is repaired in
[m2-gap-map-506.md](m2-gap-map-506.md) (same repair label). Section 5's
"for every guarded branch" is left as written: `Psi_long` is a test on a
length-`L` candidate, so a guarded branch already has `|g| = L` under the
interface reading; the explicit cap is what Theorem 2.1 now states.

## 4. Item 3 - the exact obstruction: PASS

The note states the far-singleton obstruction of the merged O5 record: the
tuple

```
(P, P_0, S_sum, Sigma0, S1, P[N=0]) = (7/20, 1/5, 73/100, 29/50, 3/20, 7/100)
```

satisfies every recorded inequality and has `Psi_0 = 2 P_0 - P - 1/10 =
-1/20 < s`. I recomputed every line independently from the box as stated in
[x10-o5-res14-506.md](x10-o5-res14-506.md) Theorem 2.1 (with its repair
R-O5R14-1): `P = 7/20 > 1/3`; `P <= c - 2 z_0(400) + s <= 0.588869560347`;
`Psi_0 < s`; `Q = 3/20 > (7/30 - s)/2`; `P_0 <= (P+1/10+s)/2`;
`z_0(400) <= 7/100 < z_need`; `T_exact = 0 <= (s - Psi_0)/2`; the run line
`0 <= (s - Psi_0)/2`; the four res10 floors `Phi = -0.059778...`,
`P - c = -0.209556...`, `2(p_loc - Sigma0) - P - 1/10 = -0.069557...`,
`P - 2 S1 - 1/10 = -1/20`; `P_0 = 1/5 >= p_loc - Sigma0 = 0.190221...`;
`P_0 <= min(P, p_loc)`; `Q <= 1 - p_loc - P[N=0] = 0.159778...`;
`P_0 = P - S1`; `S1 = S_sum - Sigma0`; `Sigma0 <= S_sum`. All hold, so no
conjunction of the recorded inequalities implies the target
(x10-o5-far2-506.md Proposition 2.5 and Theorem 2.6, audited). This is a
method obstruction, not a refutation of O5: the note says so and the exact
frontier word `F1_140` has `Psi_0 = +0.047897... > s`.

## 5. Item 4 - the exact computations: PASS with R-O4BS-1

**The packet verifier reruns.** `python3 docs/research/verify_506_x10_o4_bslice.py`
prints `OK: 173 exact checks passed (default)` and
`OK: 199 exact checks passed (mutations)`, as pinned; about `0.04` s and
`14` MB peak RSS.

**The meaningful independent recomputation.** My verifier recomputes:
- `p_loc` in two closed forms (`(19/20)^16 (7/4)` and `16 q^16 - 15 q^17`),
  matching the note's exact fraction and its truncation;
- `s(400) = sqrt(ln 2/800)` from its own `ln 2` bracket, and the truncations
  of `s`, `c = 2 - 2 p_loc + 1/10`, `z_need = (c+s-1/3)/2`,
  `(7/30-s)/2`, and `c - 2 z_0(400) + s <= 0.588869560347`;
- the algebraic identity `1 - p_loc - z_need = (7/30 - s)/2` exactly in `s`;
- the witness mechanism at `L = 10..20` by **direct deletion enumeration**:
  the `h = L+1` deletions of `S = A^9 C^{L-8}` are exactly `9` copies of
  `A^8 C^{L-8}` and `L-8` copies of `S' = A^9 C^{L-9}`, and the average of
  their cyclic `9`-spectra equals `((L-8) D(S') + 9 D(A^8 C^{L-8}))/(L+1)`
  exactly (a different organisation from the packet's read-start average);
- primitivity and the singleton-fibre criterion for both `S` and `S'`, with
  the criterion itself validated exhaustively on binary words (`h = L..2L`,
  `L <= 5`: sound for all, exact at `h = L`).

**R-O4BS-1 (the anchor-admission display of `[B]` is wrong).** The note said
`W(A^9) = sum_{j=1}^{9} 60^{-j} + (L-10) 60^{-9}` with window multiset
`A^{9-j} C^j`, `j = 0..9`, plus `L-10` copies of `C^9`. In `D(S')` the exact
weight is `W(A^9) = sum_{w != A^9} 60^{-d(w,A^9)}` over the cyclic
`9`-windows of `S'`. I recomputed it exactly: at `L = 10` it is `3/20`
(above `1/20`); at `11 <= L <= 16` it is respectively
`8/225, 7327/216000, 24407/720000, 1054373/31104000,
395389831/11664000000, 31631186441/933120000000`, all below `1/20`; and for
`L >= 17` the window multiset is `A^9`, `A^{9-j}C^j` and `C^jA^{9-j}`
(`j = 1..8`) and `L-17` copies of `C^9`, so
`W(A^9) = 2 sum_{j=1}^{8} 60^{-j} + (L-17) 60^{-9}` (which at `L = 400` is the
audited `W_0 = 0.0338983051`). The claimed formula is wrong at every
displayed `L`; the packet verifier checked only that formula against `1/20`.
Repair: the note's `[B]` bullet is narrowed to the exact statement, and the
verifier now computes `W(A^9)` exactly from the spectrum (at `L = 10` it
asserts the exact `3/20`; for `L >= 11` it asserts `< 1/20`).

## 6. Item 5 - imports at audited scope, repaired forms: PASS with R-O4BS-3

Every imported statement is used at the scope of its audited source, in the
repaired form:
- Definition P/V, `C_506`, `N*`, `X2'`, `X5`: composition3 §1-3 (audited).
- the strong guard SG-ALL: E20,
  [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) Corollary
  SG-ALL from SG-LONG (`h >= 2L`) and the repair note's SG-2L
  (`L < h < 2L`), with the guard-long audit's R-1--R-3 and V-1--V-2 in force
  (none changes the statement's constants `(2^29, 2^200)`/`2^205`).
- the anchor refutation: [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
  Theorem 1, audited, with finding N1 (the exact false-match average is
  `W_0 + 9/(401*60^9)`), which the note quotes as a non-blocking correction.
- the `PAIR300` population example: [x10-o4-hguard-506.md](x10-o4-hguard-506.md)
  Section 2, audit R1--R2.
- the O5 residual: res8 (R-O5R8-1--7), res9 (R-O5R9-1--9; `s` and the first
  display only), res10 (R-O5R10-1--3), res11 (R-O5R11-1--2), res12
  (R-O5R12-1--2), res14 (R-O5R14-1), far2 (R-O5F2-1--3), fs
  (R-O5F-1--8). The note uses `s = sqrt(ln 2/(2L))` (R-O5R9-1), the `RES'`
  intersection in `RES'''` (R-O5F-2), the first display of res9 Corollary
  3.2 (R-O5R9-2), `Q` as the located step (R-O5R7-2/R-O5R8-2), and no
  withdrawn claim (`Tau = T_run`, `S1 <= 1 - p_loc`, the `Psi = s` crossing
  claim, the "equivalently" of the two sufficient routes).
- `PAIRWG2`/`ADMG` full `(P-sound)`: x10-o4-next Theorems GCW2/GSW2 with
  R2--R3 and [x10-o4-adm-506.md](x10-o4-adm-506.md) Theorem GS with
  R-O4A-1--R-O4A-6.

**R-O4BS-3.** The note cited `(I-PV)` for "`N*` is nondecreasing in `B`". In
the O5 record `(I-PV)` is the promise/verifier interface (`Definition P/V`,
`C_506`, `H_10`, `N*`), while monotonicity in `B` is composition3 `X5(1)`.
The note and its verifier pin now cite `X5(1)`.

I found no claim removed by an earlier audit reintroduced: the classes named
in Section 4 (`U_aud'''`, `WIDE2`, `H_adm(D)`, `H_chain(D)`, `NP1-home`,
the `E <= 1` tag-`22` stratum) are all present in the current O4/O5 gap-map
record as progress at their own scopes, and the note explicitly says none of
them is a proof of the universal clause.

## 7. Item 6 - failed approaches: PASS

The ledger records, and the note does not use: retrying the slice argument at
`h > L` (the population spacing step fails; Remark 3.3), an unguarded
slice-only branch at `B > L` (refuted; Theorem 3.1), and closing O5 from the
recorded inequalities (the box is satisfiable with `Psi_0 < s`), from the run
structure (saturated), or from the no-hit route (disjoint from `RES'''`).
Section 4 says the note adds no proof of `Psi_0 > s` and retries no recorded
failed route; that is consistent with the text.

## 8. Item 7 - scope: PASS

- `O4 stays **OPEN**`, `E22 stays **OPEN**` and `O5 stays **OPEN**` each
  occur at least once (also in Section 5, the honesty section and the ledger);
  no `O4/E22/O5 stays **CLOSED**` occurs.
- `(Info-Upper)` stays a **conjecture**; `milestone 2 is not complete`.
- exactly `eps = 1/20`: the preamble is the only noise rate; there is no other
  rate display.
- no `axiom`, `sorry` or `admit` (word-boundary search) in the note; the note
  contains no Lean, and the verifier is standard-library Python.
- the note does not claim milestone completion, a decoder, or a general lower
  bound; Theorem 2.1 is an equivalence, not a proof of O5.

## 9. Item 8 - the verifier: PASS with R-O4BS-4, findings V-O4BS-1--4

- **Counts pinned.** `EXPECTED = {"default": 173, "mutations": 199}` and the
  total is asserted per mode; after my repairs the counts are unchanged
  (`173`/`199`).
- **Every block failure fatal.** `ok` raises `SystemExit` on failure; `main`
  calls every block with no handler; the total check is fatal too.
- **Non-vacuous.** `[A]` recomputes brackets, `p_loc` and the covering end;
  `[B]` runs 11 instances of the mechanism; `[C]` checks the obstruction
  tuple and the frontier row; `[D]` pins 51 statements.
- **R-O4BS-4.** `[B]` checked `S'` only by "its `L` windows are distinct",
  which is necessary but not sufficient for the singleton `L`-spectrum
  fibre. It now uses the same successor-cycle criterion as `S`
  (`fibre_singleton`), and the note's `[B]` bullet says so.
- **V-O4BS-1 (limitation).** `[D]` is a set of exact whole-sentence
  **substring** pins with occurrence counts, not a semantic parse. It is exact
  in the sense that each pinned sentence must occur verbatim once, but text
  outside the pins is unchecked. This audit's verifier supplies the semantic
  parsing (regular expressions whose captured values are re-derived).
- **V-O4BS-2.** The module docstring says `[B]` covers `L = 10..14`; the loop
  and the note use `L = 10..20`.
- **V-O4BS-3.** The `CONST_MUTANTS` are hard-coded negations of the expected
  constants, not mutations applied to the checks; they are a weak self-test.
- **V-O4BS-4 (mutation coverage).** The packet's own mutations are `10`
  note-level and `6` constant-level. I applied `22` further mutations with my
  own parser, including statement-level ones (`C_0` product constant, general
  `delta` constant, the `|g| = L` cap, the guard scale `2^200`, the shift
  direction, `N*` monotonicity, the `h = L` split, `s`/`c`/`z_need`/band
  digits, the covering ceiling, the witness sample size, the witness word and
  length, `z_0`, the `RES'''` intersection, the `W` closed form, `E22` and
  `(Info-Upper)` status tokens); each is rejected (`6663` total checks in
  mutation mode).

## 10. Item 9 - the gap-map update: PASS with R-O4BS-2

The paragraph under O4 is labelled "Progress, not a closure ... unaudited",
keeps O4, E22 and O5 OPEN, upgrades no label, and its counts (`173`/`199`)
and the O5 constants (`s(400) = 0.029435250562...`, `P <= 0.588869560347`,
`Q > 0.101949041385...`, the box `Psi_0 = -1/20 < s`) are as in the note and
my recomputation. Two repairs: it still stated Theorem 2.1 without the
`|g| = L` cap (R-O4BS-2), and "E22 item 4 is exactly the audited guard half
plus O5" is softened to "the audited guard half plus the slice clause (O5 for
`X10'`)" because O5 is the slice clause for all of `X10'`, not only the new
slice branches. The audit `AUDIT-STATUS` paragraph is appended below it.

## 11. Repairs applied

- **R-O4BS-1** (note Section 6 `[B]`; verifier `[B]`). The anchor-admission
  weight and window multiset are corrected (exact `W(A^9)` from `D(S')`; the
  closed form `2 sum_{j=1}^{8} 60^{-j} + (L-17) 60^{-9}` for `L >= 17`; the
  exact `3/20` at `L = 10`).
- **R-O4BS-2** (note status line and ledger Result; [m2-gap-map-506.md](m2-gap-map-506.md)
  O4 paragraph). The summaries of Theorem 2.1 now carry the `|g| = L` cap;
  the "exactly ... plus O5" phrase is narrowed.
- **R-O4BS-3** (note Sections 0-2; verifier proof pin). `N*` monotonicity in
  `B` is cited as `X5(1)` instead of `(I-PV)`.
- **R-O4BS-4** (note Section 6 `[B]`; verifier `[B]`). The `S'` fibre check is
  the successor-cycle criterion, not only distinct `L`-windows.

## 12. Findings (non-blocking)

- **V-O4BS-1.** `[D]` uses exact whole-sentence substring pins rather than a
  semantic parse; the exact parsing is supplied by this audit's verifier.
- **V-O4BS-2.** The packet verifier's docstring says `L = 10..14` for `[B]`;
  the code and note say `L = 10..20`.
- **V-O4BS-3.** The `CONST_MUTANTS` are hard-coded negations, not applied
  mutations.
- **V-O4BS-4.** The packet's mutation coverage is partial; the `22` further
  mutations are in the audit verifier.

## Ledger

- **Question.** At exactly `eps = 1/20`, O4/E22 and O5/E23, the `B > L`
  slice half: is the packet's exact statement of `(P-sound)` at `B > L`, its
  reduction to the `B = L` slice for guarded length-capped branches, its
  length-cap narrowing, its guard-necessity import, its O5 obstruction, its
  verifier and its gap-map update correct and honest?
- **Result.** PASS with repairs R-O4BS-1--R-O4BS-4. Theorem 2.1 is correct
  as narrowed: `(P-sound)` for every `B >= L` at `C_0 >= 25*2^200` is
  equivalent to the slice clause at the same `C_0` for a branch whose verified
  output has `|g| = L` and implies `Psi_long_{u+3}` acceptance; the `h = L`
  half is `X5(1)` and the `h > L` half is SG-ALL (E20) with the exact shift
  `25`; the general-`delta` constant is `2^205`. The guard is genuinely
  necessary (the audited anchor witness `S = A^9 C^392`, `L = 400`, `h = 401`,
  returns `S'` with probability `> 7/8` at `u = 3` for every finite `C_0`).
  The O5 remainder and its exact obstruction tuple are as recorded, with
  `Psi_0 = -1/20 < s`. The one substantive numerical error was the `[B]`
  anchor formula (R-O4BS-1); the summaries lagged the length-cap narrowing
  (R-O4BS-2); one citation was imprecise (R-O4BS-3).
- **Epistemic class.** Independent audit: all-parameter arguments re-derived
  by reading; audited imports accepted only at their labelled scopes; exact
  finite computations as evidence for the listed instances only. No Lean,
  no milestone completion, no general lower bound.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the contiguous
  circular uniform-start read model; Definition P/V and `N*` as in
  composition3; the audited imports at their stated scopes with the repairs
  in force; the audited tip `90a6eaf3`.
- **Evidence.** Sections 2-10;
  [verify_506_x10_o4_bslice_audit.py](verify_506_x10_o4_bslice_audit.py)
  (`2817` checks default, `6663` with `--mutations`, both totals pinned,
  about `0.24` s, `16` MB peak RSS); the packet verifier rerun (`173`/`199`);
  the merged notes and audits listed in Section 1.
- **Failed approaches.** The packet's failed approaches are recorded and not
  retried (Section 7). My own: treating the pre-narrowing Theorem 2.1 as
  proved (it is not; R-O4BS-2), and trusting the packet's `[B]` anchor formula
  (it is false at every displayed `L`; R-O4BS-1).
- **Recommended next packet.** O5: prove `Psi_0 > s` on the far-singleton
  subclass of `RES' cap {1/3 < P <= c - 2 z_0 + s}` by a new joint-law lower
  bound (`Q <= 1/10` would suffice), or exhibit an above-gate word with
  `Psi_0 <= s`. Separately, register the guarded branches' `B > L` clauses in
  the selector bookkeeping.
- **Branch and commit.**
  `research/506-s50-o4bsliceaudit-20261222`, based on
  `origin/research/506-s50-o4bslice-20261222` (`90a6eaf3`) with
  `origin/optimal-noisy` (`4e6eebca`) merged; signed commits per `AGENTS.md`,
  pushed by the ssh URL `git@github.com:ottojung/assemblyp1.git`.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O4BS-1-R-O4BS-4 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, O4, E22 and O5 stay OPEN, and milestone 2 is not complete**
