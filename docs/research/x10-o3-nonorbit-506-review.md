# Independent audit: x10-o3-nonorbit-506 (O3 front form, `S0` at `rho = 0`, and the `q = 12` refutation of NONORBIT-S0)

Status: **independent audit, 2026-12-23, PASS with repair R-O3NO-1.** The
audited target is [x10-o3-nonorbit-506.md](x10-o3-nonorbit-506.md) and
[verify_506_x10_o3_nonorbit.py](verify_506_x10_o3_nonorbit.py) on branch
`research/506-s50-o3nonorbit-20261223` at
`a83e44c5fbc68ef98e1293b2a5e67de4096ce8a3`. This audit was carried on
`research/506-s50-o3nonorbitaudit-20261223`, based on the target branch with
`origin/optimal-noisy` merged in. I did not write the target. I checked it
from scratch.

Scope lock (recalled): #506 milestone 2, exactly `eps = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`.

Documents read before starting, in their repaired/audited forms: the scope
lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
O3/E16 entry of [m2-gap-map-506.md](m2-gap-map-506.md) including its
AUDIT-STATUS lines; [x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md)
and [x10-o3-forceshort2-506-review.md](x10-o3-forceshort2-506-review.md)
(R-O3FS2-1..2); [x10-o3-middle-506.md](x10-o3-middle-506.md) and
[x10-o3-middle-506-review.md](x10-o3-middle-506-review.md) (R-O3MD-1..3);
and the target note and verifier. Only repaired/audited forms were used.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem FRONT-FORM region split correct, and the `q = 12` witnesses genuine counterexamples to the `q-1` route | **PASS with repair R-O3NO-1** (algebra correct; one false justifying parenthetical) |
| 2 | NONORBIT-S0 correctly reported as unproved (or proved), and the data suggestions `S0 <= 2q` / `3q-2` not presented as theorems | **PASS** (correctly reported REFUTED; the `rho = 0` theorem is a separate proved statement; both suggestions labelled unproved) |
| 3 | No `c = 2` closure, no `c = 3`, no refuted claim retried | **PASS** |
| 4 | O3/E16 remains OPEN, exactly `eps = 1/20`, no new axiom/`sorry`/`admit` | **PASS** |
| 5 | Verifier rerun pinned/non-vacuous, and an independent audit verifier | **PASS** |

AUDIT-STATUS: <<Independent audit `o3nonorbitaudit-20261223` (2026-12-23), [x10-o3-nonorbit-506-review.md](x10-o3-nonorbit-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_nonorbit_audit.py](verify_506_x10_o3_nonorbit_audit.py), no shared code, standard library only, own list-based definitional engine cross-checked against an independent bit-mask engine, `OK` default `41018` checks `17.8` s, `--deep` `OK` `101528` `32.9` s, `--mutate` `8/8`, `13.3` MB peak): item 1 **PASS with repair** R-O3NO-1 (Theorem FRONT-FORM's region split re-derived: `C2_s = X(s)` since `s+j <= s+q-1 < A`; every `C3` index is in the `H` region since `s+q-k <= -1`; the band split at `x0 = A-s-q` and at `A` gives `B_s = -R(s)+Y(s)-RH(s)` from the three `q`-window telescopings, and the RD form follows by expanding `H = F - Delta`; the parenthetical `x <= G-s-q-1 < A (as s >= 1)` is false -- `s <= k-q-1` gives `G-s-q > G-k` -- repaired in the note, conclusion unchanged; the `q = 12` witnesses are genuine: at `(rho,k) = (2,20),(2,30),(2,32),(10,28),(10,30)` the words `923,403,403,403,403` are primitive, all `L_1..L_11` vanish definitionally at the least `G`, at `G+q` and at `d = 2q`, the least witnesses are `923/403/403/403/403` with `4/24/24/24/24` survivors, exact `S0 = 12,20,24,20,20`, maximum `24 = 2q` over `242` pairs and exactly those five above `q-1`); item 2 **PASS** (NONORBIT-S0 is reported REFUTED, not proved, and no scan at `q <= 11` or `q = 13` deep finds a counterexample, so `q = 12` is least; Theorem NONORBIT-S0-RHO0 re-derived by the Parseval step `|E_i|^2 = C(0)` and `E_0 = 0`; the data suggestions `S0 <= 2q` and `S0 <= 3q-2` are explicitly unproved); item 3 **PASS** (no whole-`c=2` closure, `c = 3` NOT STARTED, and LIMIT-FORCE(1), unrestricted periodicity and rotation closure are recorded and unused; LIMIT-Z is cited only as context); item 4 **PASS** (`O3`/`E16` stay **OPEN**, exactly `eps = 1/20`, and the branch changes only two research documents, one gap-map NOTE and one stdlib verifier -- no Lean, `axiom`, `sorry` or `admit`); item 5 **PASS** (packet verifier rerun default `OK 710805`, `--deep` `OK 3129747`, `--mutate 8/8`; every pin is reproduced by the audit verifier -- `A 18800/69488`, `B 770/1400`, `C 1680/5752` (`2520/13816`), `D 770/670612` (`1058/3029332`), `E`, `F` maxima `1,2,3,5,5,9,9` and non-orbit/orbit maxima `(1,1,2,3,4,5,6)`/`(4,7,10,13,16,19,22)`, `G 12928`, `H 60/55/54`). `O3` stays **OPEN**, `E16` stays **OPEN**.>>

## 1. Commands run

- `python3 docs/research/verify_506_x10_o3_nonorbit.py` -> `OK
  x10-o3-nonorbit default 710805` (12.5 s).
- `python3 docs/research/verify_506_x10_o3_nonorbit.py --deep` -> `OK
  x10-o3-nonorbit deep 3129747` (26.7 s).
- `python3 docs/research/verify_506_x10_o3_nonorbit.py --mutate` -> `OK
  x10-o3-nonorbit mutate 8/8` (20.9 s).
- `python3 docs/research/verify_506_x10_o3_nonorbit_audit.py` -> `OK
  x10-o3-nonorbit-audit default 41018` (17.8 s; `13,288` KB maxrss).
- `python3 docs/research/verify_506_x10_o3_nonorbit_audit.py --deep` ->
  `OK x10-o3-nonorbit-audit deep 101528` (32.9 s).
- `python3 docs/research/verify_506_x10_o3_nonorbit_audit.py --mutate` ->
  `OK x10-o3-nonorbit-audit mutate 8/8` (31.1 s).
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1696 gap-map
  checks passed` before this audit's AUDIT-STATUS (re-run after the edit;
  Sec. 7).
- `python3 scripts/check-research-docs.py` -> `research documentation
  integrity checks passed`.
- `git diff --name-status origin/optimal-noisy...origin/research/506-s50-o3nonorbit-20261223`
  -> only `docs/research/m2-gap-map-506.md` (2 lines), the target note and
  the target verifier; no Lean file.

## 2. Item 1: the FRONT-FORM region split and the `q = 12` witnesses

### 2.1 The region algebra, redone

At the limit instance `d = q`, `m = G+q`, `G = rho (mod q)`,
`G >= s+q+k`, put `A = G-k`, `x0 = A-s-q`, `e_x = z_x - P_x`. Lemma E-FIX
(audited) gives `e_x = F(x)` for `x < A` and `e_x = H(x)` for `A <= x < G`
(by `(x+k) mod G = x+k` below `A` and `= x+k-G = x+k-rho (mod q)` above).
Lemma E-ID-BAND gives `E_s = B_s + C2_s + C3_s` with
`B_s = sum_{x<G-s-q} e_x e_{x+s+q} - sum_{x<G-s} e_x e_{x+s}`,
`C2_s = sum_j Delta_j e_{s+j}`, `C3_s = -sum_j Delta_j e_{G-s-q+j}`.

- **C2.** `s+j <= s+q-1 < A` because `A >= s+q`; hence `C2_s = X(s)`.
- **C3.** `G-s-q+j = rho-s+j (mod q)` and it is `>= A = G-k` exactly when
  `j >= s+q-k`; in the front range `s <= k-q-1` this threshold is `<= -1`,
  so every `j` is in the `H` region and `C3_s = -X_H(rho-s)`.
- **B1.** The first factor is `F` below `A` and `H` above; the second factor
  is `H(x+s+q)` exactly for `x >= x0`. Splitting gives
  `sum_{x<x0} FF(x+s+q) + sum_{x0<=x<A} FH(x+s+q) + sum_{A<=x<G-s-q} HH(x+s+q)`.
- **B2.** The second factor is `H(x+s)` exactly for `x >= x0+q = A-s`;
  splitting gives `-sum_{x<x0+q} FF(x+s) - sum_{x0+q<=x<A} FH(x+s) - sum_{A<=x<G-s} HH(x+s)`.
- **Telescoping.** Every summand is `q`-periodic:
  `sum_{x<x0} FF(x+s+q) - sum_{x<x0+q} FF(x+s) = -sum_{x=x0}^{x0+q-1} FF(x+s) = -R(s)`
  (needs `x0 >= 0`), the `FH` difference is `sum_{y=A+s}^{A+s+q-1} FH(y) = Y(s)`,
  and the `HH` difference is `-sum_{y=A+s}^{A+s+q-1} HH(y) = -RH(s)`.

So `L_s = -R(s)+Y(s)-RH(s)+X(s)-X_H(rho-s)`. For the RD form,
`H(c) = F(c)-Delta_{c+k-rho}` gives `Y(s) = R(s)-X(rho-s-k)`,
`RH(s) = R(s)-X(rho-s-k)-X(rho+s-k)+RD(s)` and
`X_H(t) = X(t)-RD(t+k-rho)`, hence
`L_s = -R(s)+X(s)-X(rho-s)+X(rho+s-k)-RD(s)+RD(k-s)` (`RD` even). Both
identities are also checked at every word by my verifier in block A, which
reproduces the packet's `18800` default and `69488` deep evaluations.

The one defect: the note justified the B1 first factor by
"`x <= G-s-q-1 < A` (as `s >= 1`)", which is false -- in the front range
`s <= k-q-1` one has `G-s-q >= G-k+1 > A` -- even though the displayed split
correctly separates the range at `A`. Repair R-O3NO-1 corrects the
justification; the conclusion is unchanged.

### 2.2 The `q = 12` witnesses

At `(rho,k) = (2,20),(2,30),(2,32),(10,28),(10,30)` the pinned words
`923,403,403,403,403` have `minperiod = 12`, satisfy `q ∤ k`, `rho != k mod q`,
`k >= q`, and every `L_s`, `1 <= s <= 11`, vanishes definitionally at the
least `G = s+q+k` (rounded to `rho`), at `G+q` and at `d = 2q`; the pairs are
checked with the list engine, the bit-mask engine and, for `(2,20)`, the
opposite rotation convention (witness `806`). The least witness of each pair
is `923/403/403/403/403` with `4/24/24/24/24` surviving words at `s = 11`,
and the exact values are `S0 = 12,20,24,20,20`. Over all `242` non-orbit
pairs at `q = 12` the maximum is `24 = 2q` (at `(2,32)`) and exactly the five
pinned pairs exceed `q-1`, so the refutation is genuine and not an artifact
of one rotation direction.

## 3. Item 2: the status of NONORBIT-S0 and of the data suggestions

`NONORBIT-S0` is reported **REFUTED**, not proved, and the refutation is
correct (item 1). The separate `rho = 0` theorem
`S0(q,0,k) <= q-1` is genuinely proved: at `rho = 0`, `L_s = -C(s)` with
`e_c = p_{c+k}-p_c`; if a primitive `p` had `C(s) = 0` for `1 <= s <= q-1`,
then `C(s) = 0` for every `s != 0 (mod q)` and the root-of-unity expansion
gives `|E_i|^2 = C(0)` for every `i`; `E_0 = sum_c e_c = 0` forces `C(0) = 0`
and `e = 0`, so `k` is a period and `minperiod | gcd(q,k) < q`, a
contradiction. My verifier reproduces the identity `L_s = -R(s)` as forms
(`1680` lags default, `2520` deep) and the finite mechanism
`exists s <= q-1, R(s) != 0` at every primitive word (`5752` triples
default, `13816` deep). The exact data suggestions `S0 <= 2q` and
`S0 <= 3q-2` are explicitly labelled unproved in Sec. 5.5 and the ledger;
only the finite facts `max = 24` at `q = 12` and the scanned tables are
stated. The `q = 12` scan is the least `q`: my independent scan of every
non-orbit pair over `k in [q,3q]` (complete for every `k >= q` by K-RED)
finds no primitive common zero of the prefix at `q <= 11` (`770` pairs,
`670612` primitive evaluations) or at `q = 13` (`--deep`, `288` more pairs,
`2358720` more evaluations).

## 4. Item 3: claim scope and refuted routes

- **No `c = 2` closure** is claimed: the middle window
  `(G-2q+1)/2 < k < (G+2q-1)/2` at `d = q` stays OPEN (verdict row 8, Sec. 6),
  and `E-FORCE` for `rho != 0` in general / `ROT-CLS-(1)` for `h >= 2d` stay
  OPEN (row 9). The `rho = 0` window cover is explicitly a corollary on the
  audited imports, not a closure.
- **No `c = 3` started**: row 10 and the ledger say NOT STARTED.
- **No refuted claim retried**: `LIMIT-FORCE(1)` is recorded false
  (R-O3RZ-1) and not used; unrestricted periodicity at `q = 8` is recorded
  refuted (R-O3FS-5) and Lemma PERIOD is only the restricted `s >= k`
  statement (no proof here uses `PERIOD`); rotation closure at `q = 6` is
  recorded and not used (`REFL` is the reflection bijection). `LIMIT-Z` is
  cited as context and is not assumed by any proof; I found no use of a
  repaired or refuted claim in an unrepaired form.

## 5. Item 4: labels, noise rate and axioms

`O3` and `E16` stay **OPEN** in the verdict table, Sec. 6, the ledger and the
gap map; no leaf is upgraded and milestone 2 is not claimed complete. The
scope is exactly `eps = 1/20`; no other noise rate appears. The branch
changes only two research documents, the two-line gap-map NOTE and one
standard-library Python verifier: there is no Lean file and no new `axiom`,
`sorry` or `admit`.

## 6. Item 5: the verifiers

**Packet verifier.** Rerun `OK` default (`710805` checks, 12.5 s), `OK
--deep` (`3129747`, 26.7 s), `8/8` mutations (20.9 s). Every returned count is
compared against `PINS`/`DEEP_PINS`; `check` raises and `main` returns
nonzero on failure; all decisions are exact integer equalities with no
randomness and no floating point. The pins are non-vacuous: my independent
verifier reproduces every one of them exactly (see below).

**Audit verifier.** [verify_506_x10_o3_nonorbit_audit.py](verify_506_x10_o3_nonorbit_audit.py)
is written from scratch for this audit, standard library only, with two of
its own engines: a list-based definitional two-arc engine with explicit
circular-pair loops, and a bit-mask engine, cross-checked against each other
(block G, `12928` comparisons). It independently reproduces:

- A: `18800` FRONT-FORM/FRONT-RD word evaluations (`69488` deep).
- B: `770` K-RED cases (`1400` deep).
- C: `1680` `rho = 0` lags and `5752` support triples (`2520`, `13816` deep).
- D: `770` no-counterexample pairs and `670612` primitive evaluations
  (`1058`, `3029332` deep, adding `q = 13`).
- E: the five pinned pairs, their least witnesses, survivor counts, exact
  `S0`, maximum `24` and the five pairs above `q-1`.
- F: the context pins `t < q` maxima `1,2,3,5,5,9,9`, the witnesses
  `58,4,20,4,2`, and the non-orbit/orbit maxima `(1,1,2,3,4,5,6)` /
  `(4,7,10,13,16,19,22)` at `q <= 8`.
- H: the span census `60/55/54`.

Default `OK` in `17.8` s, `--deep` `OK` in `32.9` s, `--mutate` `8/8` in
`31.1` s, `13.3` MB peak -- far below `1.5` GB and the `20`-minute budget.

## 7. Repairs made

- **R-O3NO-1 (2026-12-23, expository, Sec. 2.2 of the note).** The
  parenthetical justification "`x <= G-s-q-1 < A` (as `s >= 1`)" is false in
  the front range (`s <= k-q-1` gives `G-s-q > G-k = A`); it is replaced by
  the correct statement that the first band factor is `F(x)` for `x < A` and
  `H(x)` for `x >= A` (the range reaches past `A`), with the split at `A`
  unchanged. No formula, count or label changes.

After the edit, the target note still has the same theorem statements; the
packet verifier is unaffected (it does not read the note) and my audit
verifier is unaffected. `python3 docs/research/verify_506_m2_gap_map.py`
prints `OK` and `python3 scripts/check-research-docs.py` passes.

## 8. Residual risk / not claimed

- The field-side imports (`E-ID-BAND`, `E-FIX`, `E-RHO0` with R-O3SB-4,
  `S0-BOUND-MID`, `LIMIT-REDUCTION`, `REFL` as a bijection, `EFORCE-ROTCLS`,
  `M-IND`, `L-IND`) are used as audited records; this audit does not
  re-prove them.
- The exact computations are complete only for their stated finite ranges;
  the FRONT-FORM identity is checked exhaustively at `q <= 5` (`q <= 6`
  deep) and by hand for all `q`.
- `S0 <= 2q` and `S0 <= 3q-2` are unproved; the middle window, `E-FORCE` for
  `rho != 0` and `ROT-CLS-(1)` for `h >= 2d` remain OPEN; `c = 3` is not
  started.
- Timing and peak memory are environment-dependent: here the packet
  verifier peaks at `13.1` MB (note: `11.5` MB) and its `--mutate` run takes
  `20.9` s (note: about `8` s); both are far inside the budget.
- `O3`/`E16` remain OPEN. No leaf upgraded. Milestone 2 is not complete.

## 9. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, E16): independent audit of
[x10-o3-nonorbit-506.md](x10-o3-nonorbit-506.md) and its verifier on branch
`research/506-s50-o3nonorbit-20261223` at `a83e44c5`: is the FRONT-FORM
region split correct, are the `q = 12` witnesses genuine counterexamples to
the `q-1` route, is NONORBIT-S0 kept open (or refuted), are the data
suggestions kept as suggestions, is O3/E16 kept open with exactly
`eps = 1/20` and no new axiom, and is the verifier pinned and non-vacuous
with an independent audit verifier?

**Result.** Yes on all items, with one expository repair. The region algebra
is re-derived and correct (`C2 = X(s)`, all `C3` indices in the `H` region,
`B_s = -R(s)+Y(s)-RH(s)` by three `q`-window telescopings; the RD form by
`H = F-Delta`); the one false parenthetical is repaired (R-O3NO-1). The five
`q = 12` witnesses are primitive with all `q-1` prefix values zero at three
`G` and two `d` and in both rotation conventions; exact `S0` is
`12,20,24,20,20`, the maximum over `242` pairs is `24 = 2q` and exactly five
pairs exceed `q-1`; no counterexample exists at `q <= 11` or `q = 13` deep.
NONORBIT-S0 is reported REFUTED (not proved), the `rho = 0` theorem is
re-derived, and `S0 <= 2q` / `3q-2` stay unproved. No `c = 2` closure, no
`c = 3`, no retried refuted claim; O3/E16 OPEN; `eps = 1/20`; no
Lean/axiom/`sorry`/`admit`. The packet verifier reruns with every pin, and
the from-scratch audit verifier reproduces every pin exactly.

**Epistemic class.** Audit of analytical proofs plus independent exact
finite computation. The audited note's own classes: Theorem FRONT-FORM and
Corollary FRONT-RD (PROVED from the audited E-ID-BAND and E-FIX), Corollary
K-RED (PROVED), Theorem NONORBIT-S0-RHO0 and Corollary WINDOW-RHO0 (PROVED
from audited E-RHO0 and the audited conditional NONORBIT-COVER), the
refutation of NONORBIT-S0 (COMPUTED exact at `q = 12`; the conjecture's
status is REFUTED), the `S0` tables (COMPUTED exact, finite ranges). This
review adds no mathematical result except the re-derivations and the repair
of one justification.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): exactly
`eps = 1/20`, milestone 2, unknown `h >= L >= 2`, common read length `L`,
estimator knows neither `h` nor `B`, `N_A <= C N*(B,L,delta)`, `O(nL)`; the
audited imports of the `c = 2` chain at their repaired scopes; `5m < 6L`,
`G >= L` (`h >= d`) where the two-arc form is used; `G = rho (mod q)`;
`d = q` in the limit form; exact integer arithmetic; primitivity and
non-orbit only where stated.

**Evidence.** The packet verifier (`OK` default `710805`, deep `3129747`,
`8/8` mutations), the independent audit verifier (`OK` default `41018`,
deep `101528`, `8/8` mutations, `13.3` MB), the re-derivations of Secs. 2-4,
the gap-map verifier (`1696` checks before the audit line) and the
research-docs check.

**Failed approaches.** None retried. `LIMIT-FORCE(1)`, unrestricted
periodicity and rotation closure remain recorded and unused; the `q-1`
route is now refuted rather than retried; no `k`-uniform non-orbit `S0`
bound beyond the audited `S0 <= q+k-1` is obtained; `c = 3` not started.

**Recommended next packet.** (i) A `k`-uniform non-orbit `S0` bound
(`S0 <= 2q` or `3q-2` are suggested only by exact data) or a non-vanishing
argument at the window edges; (ii) the `G <= 6q-4` part of the `rho = 0`
window per `q`; (iii) only then `c = 3`.

**Branch and commit.**
`research/506-s50-o3nonorbitaudit-20261223`, based on
`origin/research/506-s50-o3nonorbit-20261223` with `origin/optimal-noisy`
merged; this review, the audit verifier, the R-O3NO-1 note repair and the
gap-map AUDIT-STATUS are committed there (signed commit, `Co-authored-by`
per AGENTS.md; see the branch tip for the hash).

Overall for merge into `optimal-noisy`: **PASS with repair R-O3NO-1 (the false parenthetical in the band-sum justification is corrected; the FRONT-FORM/FRONT-RD algebra, K-RED, the `rho = 0` Parseval theorem and the `q = 12` refutation witnesses all check out and every pin is reproduced independently; O3/E16 remain OPEN).**
