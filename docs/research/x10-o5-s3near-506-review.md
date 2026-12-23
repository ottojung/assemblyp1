# Independent audit: x10-o5-s3near-506 (O5 near-involved triple-hit bound, B=L, eps=1/20)

Status: **independent audit research note, PASS with repairs per item (R-O5S3N-1,
R-O5S3N-2, R-O5S3N-3, all applied on this audit branch); no closure is claimed, no
general lower bound is proved, the universal O5 statement stays OPEN, and it is
not Lean-checked. O5 stays OPEN.**

Session 51, 2026-12-23, branch `research/506-s50-o5s3nearaudit-20261223`, based
on `origin/research/506-s50-o5s3near-20261223` at
`033c2cb6cb3c2a6efd48403534e6e3798c9e3f4a` (note
[x10-o5-s3near-506.md](x10-o5-s3near-506.md), verifier
[verify_506_x10_o5_s3near.py](verify_506_x10_o5_s3near.py)), with
`origin/optimal-noisy` merged first (`b7e156a5`). Exactly `eps = 1/20`
symmetric substitution; no other noise rate is considered. The scope is the
one of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2) at the slice `B = L` of the `X10'` branch; the estimator is
blind to `h` and `B`, the target is `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`, and no `B > L` claim is made or audited here.

Context read first on `origin/optimal-noisy`: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O5/E23
section of [m2-gap-map-506.md](m2-gap-map-506.md) (E23 OPEN); the target note
and verifier; [x10-o5-s3ub-506.md](x10-o5-s3ub-506.md) with
[x10-o5-s3ub-506-review.md](x10-o5-s3ub-506-review.md) (R-O5S3-1..2);
[x10-o5-orderk-506.md](x10-o5-orderk-506.md) with
[x10-o5-orderk-506-review.md](x10-o5-orderk-506-review.md) (R-O5O5-1..3);
[x10-o5-mass-506.md](x10-o5-mass-506.md) with
[x10-o5-mass-review-506.md](x10-o5-mass-review-506.md); and the imported O5
record they cite ([x10-o5-order3c-506.md](x10-o5-order3c-506.md) with
[x10-o5-order3c-506-review.md](x10-o5-order3c-506-review.md)
(R-O5O3C-1..4), [x10-o5-order4-506.md](x10-o5-order4-506.md) with
[x10-o5-order4-506-review.md](x10-o5-order4-506-review.md) (R-O5O4-1..5),
[x10-o5-jointlaw-506.md](x10-o5-jointlaw-506.md) with
[x10-o5-jointlaw-506-review.md](x10-o5-jointlaw-506-review.md)
(R-O5JL-1..8), [x10-o5-fs-506.md](x10-o5-fs-506.md) with
[x10-o5-fs-506-review.md](x10-o5-fs-506-review.md) (R-O5F-1..8)). Only
repaired/audited forms are used as imports, and this audit re-opens no
imported statement: where a merged display is found inconsistent
(R-O5S3N-2) the finding is recorded here and the imported note is left
unchanged.

Independent verifier (this audit):
[verify_506_x10_o5_s3near_audit.py](verify_506_x10_o5_s3near_audit.py) (my own
code, no shared code, no repository module imported, Python standard library
only, no numpy, exact `Fraction`/integer arithmetic, no randomness, one
process). Result: `OK: x10-o5-s3near audit: 103 checks passed, 130.3s` (peak
memory a few tens of MB). It contains two engines written from the
definitions: a run engine for a single origin (`O_sigma` iff some `w`-run of
read positions agrees with the shifted truth `Z[v - sigma]`, no automaton) and
a trie/failure engine over the `w` rotations with a per-origin hit mask for
arbitrary origin sets. Both are validated against exhaustive enumeration of
every read on short words (`ACGTACGA`, `w = 2`, all origins and several origin
sets), the run and pattern formulations are checked equal on every read, and
the moment DP is checked against brute force at `R = 1, 2`. It then
independently reproduces `p_loc = (19/20)^16*(7/4)`, `S_near`, `S_far`,
`S_sum`, `Sigma0_near`, `Sigma0`, `NNSUM`, `T2_disjoint`, `T2_close`,
`NFCLOSE`, `FFFAR_sum`, `FFCLOSE_sum`, `T1`, the T3 count and every repaired
display.

Target verifier rerun after the repairs:
`python3 docs/research/verify_506_x10_o5_s3near.py` => `ALL CHECKS PASSED
(40 checks), elapsed=95.1s` (35 checks before R-O5S3N-3). It loads
`verify_506_x10_o5_fs.py` and `verify_506_x10_o5_order3.py` with numpy-import
lines stripped (same pattern as `verify_506_x10_o5_s3ub.py`, documented in the
note); numpy is not installed in this environment.

## 0. Verdicts

AUDIT-STATUS: <<Independent audit `o5s3nearaudit-20261223` (2026-12-23), [x10-o5-s3near-506-review.md](x10-o5-s3near-506-review.md) §0. Verdicts: item 1 **PASS with repairs** R-O5S3N-1 (the T4 close-origin count 60 is not justified: the exact maximum is 89, mean 71.39 over the 9705 close pairs; repaired to the exact per-pair count, T4 <= 4.508355036005) and R-O5S3N-2 (the window end 0.068582396361 came from the 9-decimal Sigma0 display via R-O5S3-1; the exact-input value is 0.068582396570, as in R-O5O3C-3 and K_req-W_full = 0.246581820809); item 2 **PASS** (loose bound honestly reported, no closure); item 3 **PASS**; item 4 **PASS** (O5/E23 stay OPEN); item 5 **PASS with repair** R-O5S3N-3 (the packet verifier did not pin the T3/T4/total/S_3 displays; repaired, 40 checks). Independent verifier `verify_506_x10_o5_s3near_audit.py` (my own code, stdlib only, no shared code, two independently validated engines, 103 checks, 0 failed, 130 s): T1, T2_disjoint, NNSUM, NFCLOSE, FFFAR_sum, FFCLOSE_sum, the T3 count and every repaired display are reproduced exactly. O5 stays **OPEN**; no milestone or lower bound is claimed.>>

| Item | Claim audited | Verdict |
|---|---|---|
| 1 | The bound/computation on the near-involved `S_3 - Triple_far` is mathematically correct and within the stated scope (`eps = 1/20`, slice `B = L`) | **PASS with repairs R-O5S3N-1, R-O5S3N-2** |
| 2 | The "close bound too loose" / budget-limited DP claim is honestly reported; no false closure of O5 | **PASS** (one timing observation recorded) |
| 3 | Imports at audited scope; no numpy dependency introduced; no new axiom/sorry/admit | **PASS** |
| 4 | O5/E23 remains OPEN; no label or milestone upgrade | **PASS** |
| 5 | Verifier reruns with pinned, non-vacuous checks; a small independent audit verifier exists | **PASS with repair R-O5S3N-3** |

### Item 1: the decomposition and the bounds (PASS with repairs)

The decomposition `S_3 - Triple_far = T1 + T2 + T3 + T4` is exact: the four
classes partition the unordered triples of nonzero origins by how many are in
`Near = {1 <= cyc(d,0) <= 30}`, and for a pairwise-far triple the four hit
windows (31 positions each, disjoint at distance >= 31) give
`P[O_0 O_a O_b O_c] = p_loc f(a) f(b) f(c)` by the audited product law (I-Z),
so the all-far pairwise-far class cancels exactly against `Triple_far`
(Lemma 2.1 of the note; checked here to be a pure partition identity).

Reproduced exactly by my engines: `T1 = 0.000011299202894421...`;
`T2_disjoint = 0.002894131396569749...`; `T2_close <= 0.127961770000043...`
(45880 close terms); `T2_ub = 0.130855901396612989...`; `NFCLOSE =
0.017251918822...` (930 pairs); `FFFAR_sum = 0.163989460451...`;
`FFCLOSE_sum = 0.077316078223...`; `S_far = 0.807772652171...`;
`S_near = 0.247397900402...`; `Sigma0_near = 0.168674284541...`;
`NNSUM = 0.004772077715...`; `p_loc*FFFAR_sum = 0.126308236...` (audited
Pair_far) and `p_loc*FFCLOSE_sum = 0.059550518898...` (audited FFCLOSE). The
`T2` bound is valid: `sum_{c far} P_4 = P_3 (S_far - sum_{close} f(c)) +
sum_{close} P_4 <= P_3 S_far + n_close P_3` by `P_4 <= P_3`.

The T3 bound is valid, including its count: `T3 <= Sigma0_near (FFFAR_sum +
FFCLOSE_sum) + NFCLOSE (S_far + 60) = 1.089752796661...`. For `a` near and
`b` far close to `a`, a far `c` close to `a` or `b` satisfies
`cyc(c,0) <= 30 + 30 + 30 <= 90`, and `c` far forces `cyc(c,0) >= 31`, so at
most `60` values; the exact maximum over all `(a,b)` is `59` (found `(-30,
340)`).

- **R-O5S3N-1 (T4 close-origin count; 2026-12-23).** The note's T4 line
  claimed "close third far origin bounded by count 60", giving
  `T4 <= p_loc*FFCLOSE_sum*(S_far + 60) = 3.621134414478...`. That count is
  not justified. For a fixed close far pair `(b,c)` and a far `d` close to
  `b` or `c`, the count `X_{b,c} = |(N(b) union N(c)) cap Far \ {b,c}|` is
  not bounded by 60: at `(61,91)` it is `89`, and its mean over the `9705`
  close pairs is `71.393611...` (e.g. `b = 100, c = 130` gives `d` in
  `[70,160]`, 89 far values). The T3 argument does not transfer: there
  `a` is within 30 of `0`, while here `b` and `c` are far. Repaired to the
  exact per-pair count: `T4 <= sum_{b<c far close} P[O_0 O_b O_c] * (S_far +
  X_{b,c}) = 4.508355036005...` (the uniform-count version with `89` gives
  the weaker `5.348099462524...`). The note, the verifier, the table, the
  ledger and the Section 4 derivation are updated; the total becomes
  `S_3 - Triple_far <= 5.728975033266...` and `S_3 <= 5.735236596196...`.
  The conclusion is unchanged (the window is not closed, by far).

- **R-O5S3N-2 (window end; 2026-12-23).** The note displayed the window end
  `S_2 - K_req = 0.068582396361...`, taken from the s3ub repair R-O5S3-1.
  With the exact inputs this value is `0.068582396570...`:
  `Sigma0 = 0.790838285790941...` (the 9-decimal display `0.790838286` is a
  rounding, off by `2.092e-10`), `p_loc = (19/20)^16*(7/4) =
  0.770221670140589...`, `s(400) = 0.0294352505628868...`, and
  `P = 0.335228692430462 +- 5e-16` (imported display) give
  `K_req in [0.2529485871470254, 0.2529485871470259]` and
  `S_2 - K_req in [0.0685823965707651, 0.0685823965707656]`. Two independent
  cross-checks: `K_req - W_full = 0.246581820809...` is exactly the audited
  gap display, and the order3c audit (R-O5O3C-3) had already certified
  `[0.0685823965707652, 0.0685823965707657]`. The `...361` value follows
  from treating the 9-decimal `Sigma0` display as exact, the same class of
  error R-O5O3C-3 repaired. The target note and verifier are repaired to the
  exact-input bracket; the merged [x10-o5-s3ub-506.md](x10-o5-s3ub-506.md)
  still carries `...361` and is left unchanged here (recommended follow-up).

Scope: exactly `eps = 1/20`, slice `B = L` (the note states it and proves
nothing for `B > L`), no other noise rate. My verifier's own scope checks
(`L = 400`, `60` near and `339` far origins, every span `<= L`) pass.

### Item 2: honesty about looseness (PASS)

The note states throughout that the bound is loose, that it does not close
the order-3 window, and that O5 stays OPEN; no closure or milestone is
claimed, and the ledger labels the result "certified loose upper bounds".
After R-O5S3N-1 the bound is even weaker, so nothing in the honesty claim
depends on the repair. One observation (not a repair): the Section 5 text
says the 45880 T2 close 4-origin DPs were "~0.007s each in isolation", while
the ledger says "~35ms/call"; `45880 x 0.007s` alone would be about 5.4
minutes, below the 20-minute budget, so the budget statement really rests on
the much more numerous T3/T4 close terms (about 690k four-origin joints at
the T4 counts) -- the conclusion (too slow in pure Python) is plausible and
the numbers are a record, not a proof.

### Item 3: imports, numpy, axioms (PASS)

Every import in the note's table is an audited O5 statement at its repaired
scope ((I-PV), (I-Z), (I-FS), (I-JL), (I-O3C), (I-OK), (I-O4), (I-S3UB)); no
unaudited statement is used as a premise. The target branch touches only the
note and the verifier (no Lean file, no `AssemblyP1` change), so no axiom,
`sorry` or `admit` is introduced. The verifier's own logic is standard
library; it executes `verify_506_x10_o5_fs.py`/`verify_506_x10_o5_order3.py`
with numpy-import lines stripped, which the note documents, and numpy is not
installed here. My audit verifier imports no repository module at all.

### Item 4: O5/E23 status (PASS)

O5/E23 stays OPEN: the note repeats "O5 stays **OPEN**", "no milestone is
completed" and "no general lower bound is claimed", the E23 entry keeps its
OPEN label, and this audit adds no upgrade (it adds an AUDIT-STATUS only).

### Item 5: verifiers (PASS with repair R-O5S3N-3)

Target verifier: reruns as `40 checks, 0 failed, ALL CHECKS PASSED` (95.1s).
Its exact-component checks are pinned and non-vacuous (`p_loc` closed form,
`S_sum`, `NNSUM`, `NFCLOSE`, `Pair_far`, `FFCLOSE`, `Sigma0`, exact counts,
`[T1]` DP moments against direct sums, window brackets). Its triplet-sum `T1`
is checked against the direct near sums at moments 1 and 2, and my audit
additionally validates the moment-3 accumulator at `R = 6` against the direct
triple sum (220 four-origin joints) and at `R = 30` the moments 0-2 against
direct sums.

- **R-O5S3N-3 (verifier pins; 2026-12-23).** Before the repair the verifier
  printed but did not pin `T2_disjoint`, `T2_ub`, `T3_ub`, `T4_ub`, the total,
  `S_3` upper bound or the window end (only nonnegativity and the note's
  presence pins `['T1','T2','T3','T4',...]`). Repaired: exact display pins for
  `T4_ub`, the total and the `S_3` upper bound, a `[S]` check that the window
  is not closed, the exact-count `T4` (`X4_max = 89`), and the restored
  window-end constants.

Recorded limitation of this audit: the full 34220-triple sum for `T1` at
`R = 30` was not recomputed (it would be hours of pure Python four-origin
joints); `T1` is checked through the validated accumulator at `R = 6` and the
`R = 30` moments 0-2 against direct sums, and independently reproduced by my
moment DP.

## Files

- [x10-o5-s3near-506.md](x10-o5-s3near-506.md) (R-O5S3N-1, R-O5S3N-2 applied)
- [verify_506_x10_o5_s3near.py](verify_506_x10_o5_s3near.py) (R-O5S3N-1, R-O5S3N-2, R-O5S3N-3 applied)
- [verify_506_x10_o5_s3near_audit.py](verify_506_x10_o5_s3near_audit.py) (independent audit verifier, 103 checks)
- [x10-o5-s3near-506-review.md](x10-o5-s3near-506-review.md) (this review)
- [m2-gap-map-506.md](m2-gap-map-506.md) (E23 audit status appended; O5 remains OPEN)

## Required checks

- `python3 docs/research/verify_506_m2_gap_map.py` => `OK`
- `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed`

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5S3N-1..R-O5S3N-3 (all applied on this audit branch). The decomposition, T1, T2_disjoint, T2/T3 bounds, counts and audited constants are independently reproduced; the T4 close-origin count and the inherited window end are corrected without changing the conclusion, and O5 remains OPEN (E23).**
