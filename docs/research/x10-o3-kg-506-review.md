# Independent audit of the O3-KG packet (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit; PASS with repairs R-O3KG-1 to R-O3KG-8.**
Audited packet: [x10-o3-kg-506.md](x10-o3-kg-506.md) and
[verify_506_x10_o3_kg.py](verify_506_x10_o3_kg.py) on
`origin/research/506-s50-o3kg-20261221` (tip `85344393`). Audit branch
`research/506-s50-o3kgaudit-20261221`, based on the packet branch with
`origin/optimal-noisy` merged in. Independent verifier:
[verify_506_x10_o3_kg_audit.py](verify_506_x10_o3_kg_audit.py),
written from scratch (no code shared with the packet verifier; standard
library only; exact integer and `Fraction` arithmetic; no randomness; no
floating point in any decision).

The audit uses the imported results at their audited scopes:
`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma E-FIX,
Theorem D-ZERO, Theorem LOCUS-ZERO and Lemma E-ID-BAND (R-O3PR-2), plus the
reduction `g_1 = q` of R-O3ID2-1. `ID-CUT` is treated as a CONJECTURE and
is not used. The scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) is
unchanged: exactly `eps = 1/20`, `c = 2`, `5m < 6L`, unknown length
`h >= L >= 2`, the estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)`.

## 0. Verdicts

| # | Audited item | Verdict |
|---|---|---|
| 1 | General `K = G-k` argument: Theorem KG-band and its proof, line by line; does `E`-zero on the `g_1`-periodic stratum force `b = 0`? | **PASS with repair** R-O3KG-1 |
| 2 | If refuted: exact instance with every side condition checked | **PASS** R-O3KG-2 |
| 3 | Every exact computation: rerun the verifier; recompute a meaningful part with independent code | **PASS** R-O3KG-3 |
| 4 | Imports at audited scope; no claim removed by an earlier audit reintroduced | **PASS** R-O3KG-4 |
| 5 | Failed approaches are recorded, not used | **PASS** R-O3KG-5 |
| 6 | Scope: O3 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom / `sorry` / `admit` | **PASS** R-O3KG-6 |
| 7 | The verifier: counts pinned, every block failure fatal, exact arithmetic, non-vacuous, `>= 10` mutations including statement-level ones | **PASS with repairs** R-O3KG-7 |
| 8 | Gap-map update: accurate, labelled unaudited, no label upgraded | **PASS** R-O3KG-8 |

AUDIT-STATUS: <<item 1 **PASS with repair** R-O3KG-1 (the KG-band theorem, `d = q`, `q | k` and `G >= 2k+q-1`, is proved correct line by line: summing the audited Lemma E-ID-BAND over the band gives `sum E_s = cut_rho/2`, so every `E`-zero `p` has `cut_rho = 0`, hence `minperiod(p) | gcd(q,rho) = g_12` and `b = 0`; the general `K = G-k` argument, Claim S, is NOT proved and stays OPEN); item 2 **PASS** R-O3KG-2 (no refutation: the exact scan `q <= 10`, `D0 <= 2`, `T in {5D0+2,7D0}`, every `rho`, every `k`, every stratum word gives `13,884` instances, `686,584` stratum words, `100,898` `E`-zero words and `0` with `b != 0`, so no counterexample and no exact refuting instance); item 3 **PASS** R-O3KG-3 (packet verifier rerun `OK` `57527` checks; independent audit verifier `OK` `59,103` checks, every pinned count recomputed matches); item 4 **PASS** R-O3KG-4 (imports `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma E-FIX, Theorem D-ZERO, Theorem LOCUS-ZERO, Lemma E-ID-BAND and R-O3ID2-1 at their audited scopes; `ID-CUT` is a CONJECTURE and is not used; no removed claim reintroduced: pure cone argument, both cuts from `ID-CUT`, rotation arguments refuted at `q = 6`, plain reversal and form permutations, `LIMIT-FORCE(1)` false); item 5 **PASS** R-O3KG-5 (the failed approaches are recorded in Sec. 9 and none is retried); item 6 **PASS** R-O3KG-6 (`O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom, `sorry` or `admit`); item 7 **PASS with repairs** R-O3KG-7 (counts pinned, every block failure fatal through `check`/`main`, exact arithmetic, non-vacuous; the independent audit verifier catches `10/10` semantic and statement-level mutations); item 8 **PASS** R-O3KG-8 (the O3 gap-map entry is labelled `UNAUDITED`, upgrades no label -- `O3` and `E16` stay OPEN -- and this `AUDIT-STATUS` is appended); `O3` stays **OPEN**>>

## 1. Item 1: the general `K = G-k` argument (PASS with repair R-O3KG-1)

**Question.** Does `E`-zero on the `g_1`-periodic stratum force `b = 0`? This is Claim S, equivalently
`Z_L ∩ locus(g_1) ⊆ locus(g_12)` (D-ZERO + LOCUS-ZERO).

**Repair (R-O3KG-1, dated 2026-12-22).** No wrong statement was found in the note; the repair is a narrowing for the record: the note proves Claim S only on the proved subcase, and the general argument stays OPEN. The narrowing is that `cut_rho = 0` => `b = 0` uses Theorem D-ZERO at its audited scope (`{b = 0} = locus(g_12)`), and the band computation is a theorem only for `d = q`, `q | k`, `G >= 2k+q-1`.

**Line-by-line check of Theorem KG-band (Sec. 4).** Hypotheses: `d = q`, `G = qT + rho > 5q`, `q | k`, `K = G - k >= k + q - 1` (i.e. `G >= 2k + q - 1`), `p in locus(g_1)`. The band `[a,b] = [K-q+1, G-q-1]` lies in the `E`-system range `[1, G-q-1]`. Telescoping (Eq. 4.1):

```
sum_{s=a}^{b} E_s = sum_{y=G-q}^{G-1} D_y - sum_{y=K-q+1}^{K} D_y
```

is exact. Lemma E-ID-BAND (audited, R-O3PR-2) gives, per `s`,
`E_s = B_s + sum_j Delta_j e_{s+j} - sum_j Delta_j e_{G-s-q+j}`. Summing
over the band:

- **B part.** `sum B_s = sum_{z=G-q}^{G-1} W(z) - sum_{z=K-q+1}^{K} W(z)`
  after cancelling the common range. For `z in [G-q, G-1]`, `G-z <= q <= K`
  (uses `G >= 2k+q-1 => q <= K`), so every `e_x` has `x < K` and vanishes.
  For `z in [K-q+1, K]`, `z >= K-q+1 >= k` (uses `G >= 2k+q-1`), so
  `G-z <= K` and every `e_x` has `x < K` and vanishes. Hence the B part is
  `0`.

- **First Delta part.** For fixed `j`, `y = s+j` meets the support `[K,G)`
  of `e` in `[K, G-q-1+j]`, of length `k-q+j = q(k_1-1)+j` (`k = q k_1`).
  On `[K,G)`, `e_y = -Delta_{(y-rho) mod q}` and `K - rho = qT - k = 0 (mod q)`
  (since `q | k`), so the window sum is `-sum_{t=0}^{q(k_1-1)+j-1} Delta_{t mod q}
  = -(k_1-1) sum Delta - sum_{i<j} Delta_i = -sum_{i<j} Delta_i` (sum Delta =
  0). Therefore the first Delta part is
  `-sum_j Delta_j sum_{i<j} Delta_i = (1/2)(sum Delta^2 - (sum Delta)^2)
  = cut_rho/2`.

- **Second Delta part.** `y = G-s-q+j` runs over `[1+j, k-1+j]`, and
  `k-1+j <= k+q-2 < K` (uses `G >= 2k+q-1`), so every `e_y = 0`. It
  vanishes.

Adding: `sum_{s=a}^{b} E_s = cut_rho/2`. Under `E`-zero this is `0`, so
`cut_rho = 0`, i.e. `minperiod(p) | gcd(q,rho) = gcd(q,G)`. Since `q | k`,
`gcd(q,rho) = gcd(q,k,G) = g_12`, and D-ZERO gives `b = 0`.

**Independent confirmation.** Every intermediate claim (B part `0`, second
Delta part `0`, first Delta part `cut_rho/2`, total `cut_rho/2`) was
recomputed with my independent engine over `3,400` instances
(`q in {3,4,5,6}`, `T in {6,8}`, every `rho`, every admissible `k` multiple
of `q`, every `p`); all hold. The pinned sharp instance just outside the
range, `(q,rho,T,k,pat) = (3,1,6,18,(0,0,1))` (`G = 19`, `K = 1`,
`2k+q-1 = 38 > 19`), has band sum `0` while `cut_rho/2 = 1`, confirming the
range is a real limitation (not a bookkeeping artefact).

**Verdict.** The proved subcase is correct. Claim S in general is NOT proved
by this argument and stays **OPEN**; its `g_1 = q` case is the `q | k` case
of `Z-G-LOCUS` at `L = G`, a **CONJECTURE**.

## 2. Item 2: refutation / exact instance (PASS R-O3KG-2)

**Verdict.** Claim S is not refuted here. The exact scan (Sec. 5.1,
recomputed independently in block D of the audit verifier) covers
`q <= 10`, `D0 <= 2`, `T in {5D0+2, 7D0}`, every `rho`, every `k`, every
`p in locus(g_1)`: `13,884` instances, `686,584` stratum words,
`100,898` `E`-zero words, `0` with `b != 0`. There is therefore no exact
refuting instance in the scanned range, and item 2 ("if refuted") is not
applicable. This is finite evidence, not a proof (the note correctly labels
it COMPUTED exact).

## 3. Item 3: exact computations (PASS R-O3KG-3)

**Packet verifier rerun.** `python3 docs/research/verify_506_x10_o3_kg.py`
prints `OK (57527 checks)` (blocks A-E, all counts pinned against `PINS`,
every block failure fatal, `--mutate` catches `5/5`).

**Independent recomputation.** My audit verifier
`verify_506_x10_o3_kg_audit.py` (written from scratch, no shared code)
prints `OK (59,103 checks)` and reproduces every pinned count:
A `1840`, B `188`, C `(8184, 147)`, C2 `(6836, 376)`, D rows through `q <= 8`
(and `q <= 10` deep), E `(350, 350)` (and `(474, 474)` deep), plus the pinned
certificate `2(E_18 + E_19 + E_20) = cut_1` at `(4,1,4,25,4)` and the sharp
instance. The independent engine uses a different code layout (direct defect
evaluation, a distinct bit engine for the scan, exact Fraction RREF for the
span census) and agrees with the packet verifier on every pin.

## 4. Item 4: imports at audited scope (PASS R-O3KG-4)

**Verdict.** The note imports `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the
`E`-system, Lemma E-FIX, Theorem D-ZERO, Theorem LOCUS-ZERO, Lemma E-ID-BAND
(R-O3PR-2) and the `g_1 = q` reduction (R-O3ID2-1), each at its audited
scope. `ID-CUT` is explicitly treated as a CONJECTURE (R-O3ID-1 /
R-O3SB-6 / R-O3IC-2) and is not used; the disagreement between R-O3ID-1 and
R-O3PR-2 is not relied on.

**No removed claim reintroduced.** The note's Sec. 9 ("Failed approaches")
confirms it does not retry: the pure cone argument (CONE-INSUFFICIENT,
R-O3ED-3), both cuts from `ID-CUT` (TWO-CUT-OBSTRUCTION, R-O3ED), rotation
arguments (refuted at `q = 6`, R-O3SY-1), plain reversal and form
permutations (R-O3S0-3, R-O3S0), `LIMIT-FORCE(1)` (false, R-O3RZ-1), the
direct `e = 0` on the stratum argument, and the `q`-periodicity transfer.
None of these appears in the proof. The audit confirms each is absent from
Secs. 2-4.

## 5. Item 5: failed approaches recorded, not used (PASS R-O3KG-5)

**Verdict.** Sec. 9 lists the failed approaches and states none is retried.
The audit confirms the proof (Secs. 2-4) uses only the audited imports and
the band computation, and does not rely on any recorded failed approach.

## 6. Item 6: scope (PASS R-O3KG-6)

**Verdict.** The note stays exactly at `eps = 1/20`, `c = 2`, `L = G`, under
the scope lock. It proves no new estimator, no lower bound and no milestone
completion. `O3` stays **OPEN**, `E16` stays **OPEN**, no leaf is upgraded,
and milestone 2 is not complete. There is no Lean formalization, no new
axiom, no `sorry` and no `admit`; `c = 3` is NOT STARTED.

## 7. Item 7: the verifier (PASS with repairs R-O3KG-7)

**Verdict.** The packet verifier pins every count against `PINS` tables,
every block failure is fatal (`check` raises `CheckError`, `main` returns
nonzero), uses exact integer/Fraction arithmetic with no floating point in
any decision, and is non-vacuous (each block checks the stated claims over
the pinned instances).

**Independent audit verifier.** `verify_506_x10_o3_kg_audit.py` has `10`
mutations (block M), including statement-level ones:
`mut_C_range_drop` (drop the `G >= 2k+q-1` hypothesis), `mut_D_counterexample`
(assert a Claim S counterexample exists), `mut_C_wrong_stratum` (apply the
band identity off the stratum), `mut_E_outside_span` (shift the pinned
certificate) and `mut_sharp_identity_holds` (assert the band identity holds
outside the range at the sharp instance). All `10/10` are caught
(`AuditError`, `main` returns nonzero). Peak memory is a few tens of MB,
well under `1.5` GB; default runtime is under a minute, far inside the
20-minute budget.

## 8. Item 8: gap-map update (PASS R-O3KG-8)

**Verdict.** The O3 gap-map entry E16 is updated with a paragraph labelled
`UNAUDITED`, reproducing the figures (`57527` checks, `5/5` mutations,
tens of MB peak). It upgrades no label: `O3` stays **OPEN** and `E16` stays
**OPEN**. This review's `AUDIT-STATUS` (above) is appended to the E16 entry
so that `python3 docs/research/verify_506_m2_gap_map.py` prints `OK`.

## Epistemic summary

**Proved (analytical).** Lemma 2.1 / Corollary 2.2 (stratum slip structure),
the trivial cases of Claim S (`g_1 | rho`, constants), Theorem KG-band
(`d = q`, `q | k`, `G >= 2k+q-1` => `E`-zero => `cut_rho = 0` => `b = 0`).

**Imported, audited at stated scope.** `TWO-ARC-CLASS`, `C2-FORM`,
`C2-DEFECT`, the `E`-system, Lemma E-FIX, Theorem D-ZERO, Theorem LOCUS-ZERO,
Lemma E-ID-BAND (R-O3PR-2), R-O3ID2-1.

**Computed exact (complete only for stated ranges).** The Claim S scan
(`q <= 10`: `13,884` instances, `686,584` stratum words, `100,898` `E`-zero,
`0` counterexamples), the sharp band instance, the span census
(`350/350` at `q <= 6`, `474/474` at `q <= 7`) and the pinned certificate.

**Open / Conjecture.** Claim S in general, the `g_1 = q` case
(`q | k` case of `Z-G-LOCUS` at `L = G`), `Z-G-LOCUS` at `L = G`, and the
general-`d` case (`d > q` needs a general-`d` band identity).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3KG-1..R-O3KG-8 (`O3` stays OPEN, `E16` stays OPEN, no leaf upgraded, milestone 2 not complete).**
