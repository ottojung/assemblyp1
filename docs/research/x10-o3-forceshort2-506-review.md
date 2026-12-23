# Independent audit: x10-o3-forceshort2-506 (O3/E16 short-end record reconciliation and the `S0 <= s0` window cover)

Status: **independent audit, 2026-12-23, PASS with repairs R-O3FS2-1 to
R-O3FS2-2.** The audited target is
[x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md) and
[verify_506_x10_o3_forceshort2.py](verify_506_x10_o3_forceshort2.py) on branch
`research/506-s50-o3forceshort2-20261223` at
`b38bdb0e85b6bfcaabfebbf602d448263bcda4ac` (merge tip; note commit
`d7af5219`). This audit was carried on
`research/506-s50-o3forceshort2audit-20261223`, based on the target branch
with `origin/optimal-noisy` merged in. I did not write the target. I checked
it from scratch.

Scope lock (recalled): #506 milestone 2, exactly `eps = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`.

Documents read before starting, in their repaired/audited forms: the scope
lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
O3/E16 entry of [m2-gap-map-506.md](m2-gap-map-506.md) (including its
AUDIT-STATUS lines); [x10-o3-middle-506.md](x10-o3-middle-506.md) and
[x10-o3-middle-506-review.md](x10-o3-middle-506-review.md) (R-O3MD-1..3);
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) and
[x10-o3-forceshort-506-review.md](x10-o3-forceshort-506-review.md)
(R-O3FS-1..6); [x10-o3-fend-506.md](x10-o3-fend-506.md) and
[x10-o3-fend-506-review.md](x10-o3-fend-506-review.md) (R-O3FD-1);
[x10-o3-force-506.md](x10-o3-force-506.md) and
[x10-o3-force-506-review.md](x10-o3-force-506-review.md) (R-O3F-1..4);
[x10-o3-period-506.md](x10-o3-period-506.md) and
[x10-o3-period-506-review.md](x10-o3-period-506-review.md) (R-O3PR-1..4,
R-O3PD-1..2); [x10-o3-period-status-506.md](x10-o3-period-status-506.md);
[m2-stat-core-506.md](m2-stat-core-506.md); and
[x10-o3-short-506.md](x10-o3-short-506.md) for `SHORT-FORCE`. Only
repaired/audited forms were used.

## 0. Summary and AUDIT-STATUS

Four items, all re-derived from the sources and all recomputed with an
independently written exact verifier:

1. **PASS.** The record reconciliation of Sec. 2.3 is correct as a
   JUDGEMENT (the commit chronology it cites is exact: the period audit
   `6af4df39` is 2026-12-23 09:11:50, the fend note `cb776394` 08:11:22 and
   its audit `d8f1a969` 08:40:58, and the m2-stat-core sentence is older at
   `582b67ec` 06:09:06), and the `S0 <= s0` arithmetic of Sec. 3 is exact.
2. **PASS with repair R-O3FS2-1.** `NONORBIT-S0` is stated OPEN and is not
   proved here; `c = 2`, O3 and E16 are not claimed closed; `c = 3` is NOT
   STARTED; the refuted routes are recorded and unused. One proof line of
   Lemma NONORBIT-COVER cited Theorem MID-COVER-S0 after establishing a
   bound on a different lag; repaired to the direct `LIMIT-REDUCTION`
   argument, conclusion unchanged.
3. **PASS.** `O3` and `E16` stay **OPEN**, no label or milestone upgrade,
   exactly `eps = 1/20`, no Lean change and no new axiom/`sorry`/`admit`
   (the branch changes two research documents, one gap-map NOTE and one
   standard-library Python verifier).
4. **PASS with repair R-O3FS2-2.** The packet verifier reruns `OK` with
   every pin (`42649139` checks default, `254310` deep, `4/4` mutations,
   `11.5` MB peak); every pin is independently reproduced. Block F's
   `21,173,600` is the verifier's counting convention, not a count of
   evaluated conditions (`10,727,493`); the note wording is clarified.

AUDIT-STATUS: <<Independent audit `o3forceshort2audit-20261223` (2026-12-23), [x10-o3-forceshort2-506-review.md](x10-o3-forceshort2-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_forceshort2_audit.py](verify_506_x10_o3_forceshort2_audit.py), no shared code, standard library only, own definitional tuple engine plus the published limit form, `OK` default `4.0` s `154247` checks, `--deep` `OK` `5.3` s `299821` checks, `14.6` MB peak): item 1 **PASS** (the record reconciliation of Sec. 2.3 reads the merged record correctly -- the period audit `6af4df39` (09:11) is newer than the fend note `cb776394` (08:11) and its audit `d8f1a969` (08:40), the fend rows do not cite it, the m2-stat-core sentence predates it at `582b67ec` (06:09), and no later note refutes PERIOD/ID-CUT/S0-BOUND-STRONG/SHORT-CLOSE-ALL -- so the judgement 'stale labels' is supported; the `S0 <= s0` arithmetic of Sec. 3 is re-derived line by line: `s0 = k + ((rho-k) mod q)`, S0-BOUND-MID at `q ∤ k`, LIMIT-FORCE at `s0`, and the two hypotheses are exactly LIMIT-REDUCTION's `S0 <= L-q-1` and `G >= S0+q+k`; Lemma BOUNDARY-S0's two equivalences and the interval complement are exact; block D counts only the `G` side, and the missing `L` side is automatic by the arithmetic and is checked at every covered instance by the audit verifier with `0` failures); item 2 **PASS with repair** R-O3FS2-1 (NONORBIT-S0 is stated OPEN and not proved; no whole-`c=2` closure; `c=3` NOT STARTED; LIMIT-FORCE(1), unrestricted periodicity and rotation closure are recorded and unused; but Lemma NONORBIT-COVER's proof cited MID-COVER-S0 after proving `G >= S0+q+k`, while its hypothesis is `s0 <= G-q-k` with `s0 = k+delta` -- false at `(q,rho,G,k) = (4,0,21,10)` where `s0 = 12 > 7`; the repair routes through LIMIT-REDUCTION at `S0`, which is exactly the same reduction and keeps the conclusion); item 3 **PASS** (`O3` and `E16` stay **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, the branch changes only docs and a stdlib Python verifier, no Lean, axiom, `sorry` or `admit`); item 4 **PASS with repair** R-O3FS2-2 (packet verifier rerun default `OK 42649139`, `--deep` `OK 254310`, `--mutate` `4/4`, `11.5` MB peak; every pin is reproduced by the audit verifier -- `A 5208/22008`, `B 240/330` maxima `(1,2,3,5,5,9,9,13)/(1,2,3,5,5,9,9,13,13)` digests `1101527312327223081`/`2158045671333637497`, `C 336/504` rows and witnesses `58`/`4`, `D 57816/12276/712` (deep `115427/25382/712`), `E 31799804`, `F 21173600` -- and the note's block-F count is clarified: `21,173,600` is the verifier's counting convention, `10,727,493` conditions are evaluated); `O3` stays **OPEN**, `E16` stays **OPEN**.>>

## 1. Commands run

- `python3 docs/research/verify_506_x10_o3_forceshort2.py` -> `OK
  x10-o3-forceshort2 default 42649139` (33.1 s; `11,552` KB maxrss).
- `python3 docs/research/verify_506_x10_o3_forceshort2.py --deep` -> `OK
  x10-o3-forceshort2 deep 254310` (1.6 s).
- `python3 docs/research/verify_506_x10_o3_forceshort2.py --mutate` -> `OK
  x10-o3-forceshort2 mutate 4/4`.
- `python3 docs/research/verify_506_x10_o3_forceshort2_audit.py` -> `OK
  x10-o3-forceshort2-audit default 154247` (4.0 s; `14,596` KB maxrss).
- `python3 docs/research/verify_506_x10_o3_forceshort2_audit.py --deep` ->
  `OK x10-o3-forceshort2-audit deep 299821` (5.3 s; `15,108` KB maxrss).
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1687 gap-map
  checks passed` before this audit's AUDIT-STATUS was appended (re-run after
  the edit; see Sec. 7).
- `python3 scripts/check-research-docs.py` -> `research documentation
  integrity checks passed`.
- `git log -1 --format='%h %ci %s'` on `6af4df39`, `cb776394`, `d8f1a969`,
  `582b67ec`, and `git merge-base --is-ancestor` on each against
  `origin/optimal-noisy` (all four are merged).

## 2. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Record reconciliation of Sec. 2.3 and the `S0 <= s0` arithmetic of Sec. 3 | **PASS** |
| 2 | NONORBIT-S0 open, no `c = 2` closure, no `c = 3`, no refuted claim retried | **PASS with repair R-O3FS2-1** |
| 3 | O3/E16 OPEN, no upgrade, exactly `eps = 1/20`, no new axiom/`sorry`/`admit` | **PASS** |
| 4 | Packet verifier pinned/non-vacuous; independent audit verifier | **PASS with repair R-O3FS2-2** |

## 3. Item 1: the record reconciliation and the `S0 <= s0` arithmetic

### 3.1 The reconciliation of Sec. 2.3

The table's readings are checked against the merged files:

- [x10-o3-fend-506.md](x10-o3-fend-506.md) §0 rows 1-4: row 1 `PERIOD
  ... OPEN (no proof)`, row 2 `ID-CUT ... OPEN / CONJECTURE`, row 3
  `S0(q,rho,t) <= q+t-1 ... OPEN (no proof)`, row 4 `d = q short-end
  remainder ... OPEN for general q`. The note does not cite the period
  packet, and its audit
  ([x10-o3-fend-506-review.md](x10-o3-fend-506-review.md)) does not mention
  it.
- [x10-o3-period-506.md](x10-o3-period-506.md) §5.2 proves
  `SHORT-CLOSE-ALL` on the audited imports; §5.1 proves
  `S0-BOUND-STRONG`; §3.2 proves `PERIOD`; §4 proves `ID-CUT`.
- [x10-o3-period-status-506.md](x10-o3-period-status-506.md) §2: the fend
  framing "is stale relative to the earlier audited
  [x10-o3-period-506.md](x10-o3-period-506.md) proof".
- [m2-stat-core-506.md](m2-stat-core-506.md) lines 41 and 65: "the
  short-end remainder `G-k in [1,q-1]`, `q ∤ k` is the last explicit gap".
- [x10-o3-middle-506.md](x10-o3-middle-506.md) §5.3: "at `d = q` this is
  not new, the short end being settled for every `d` by Corollary
  `SHORT-CLOSE-ALL` at `d = q` (R-O3PD) together with Corollary
  `SHORT-FORCE` for `d >= 2q` (R-O3SH)".

The chronology is exact: `6af4df39` (period audit) `2026-12-23 09:11:50`,
`cb776394` (fend note) `08:11:22`, `d8f1a969` (fend audit) `08:40:58`,
`582b67ec` (last m2-stat-core edit) `06:09:06`, all ancestors of
`origin/optimal-noisy`. No research-doc commit after `6af4df39` refutes
`PERIOD`, `ID-CUT`, `S0-BOUND-STRONG` or `SHORT-CLOSE-ALL` (the O3 ones are
the middle note/audit, which treats the short end as settled). The
conclusion -- the OPEN rows are stale labels, no gap-map label changed --
is a JUDGEMENT, correctly labelled, and is supported.

One nuance, not a repair: the m2-stat-core sentence does name the
short-end sub-range rather than only repeating the O3 label, so "summarizes
the gap map's O3 label" is a slight stretch; the substantive point is that
it was written before the period proof and no note reasserts it afterwards.

### 3.2 The `S0 <= s0` arithmetic of Sec. 3

Re-derived line by line:

- `s0 = min{s >= k : s = rho (mod q)} = k + ((rho-k) mod q)`, and
  `k <= s0 <= k+q-1`.
- Theorem S0-BOUND-MID needs `q ∤ k`, which the non-orbit `k` supplies. Its
  proof: at `s0`, `s0 >= k` and `s0 = rho (mod q)`, so Theorem ID-CUT gives
  `L_{s0} = -cut_k`; a primitive `p` with `cut_k(p) = 0` would have
  `minperiod(p) | gcd(q,k) < q` by Lemma CUT-A-KERNEL, contradicting
  `minperiod(p) = q`. Hence `LIMIT-FORCE(q,rho,k,s0)` and
  `S0(q,rho,k) <= s0`.
- Theorem MID-COVER-S0: the hypotheses `s0 <= G-q-k` and `s0 <= L-q-1` are
  exactly `G >= s0+q+k` and `S0 <= L-q-1` at `S0 := s0`; Theorem
  LIMIT-REDUCTION (needs `k` non-orbit and `L` admissible, both assumed)
  gives `E-FORCE`, and Theorem EFORCE-ROTCLS gives `ROT-CLS-(1)` for every
  `h`. Correct.
- The mirror: apply at `G-k`, which is non-orbit and in the window; `REFL`
  is a bijection, so `E-FORCE` transfers back. `s0(G-k) = G-k + (k mod q)`.
  Correct.
- Lemma BOUNDARY-S0: `s0(k) <= G-q-k <=> 2k+delta <= G-q` is a
  rearrangement; `s0(G-k) = G-k+delta' <= k-q <=> 2k >= G+q+delta'`;
  the complement is `G-q-delta < 2k < G+q+delta'`. `delta + delta'` is
  `rho` when `k mod q <= rho` and `rho+q` otherwise; the interval lengths in
  `k` are `q+rho/2` and `(3q+rho)/2`, both `< 2q`, so at most `2q-1`
  integers. Correct.
- The pinned strict examples are exact: `(4,0,28,11)` has
  `delta = 1`, `2k+delta = 23 <= 24 = G-q` and `21 < 22 < 35`;
  `(4,0,28,17)` has `2k = 34 >= 33 = G+q+k mod q` and `21 < 34 < 35`.

The packet verifier's block D counts `direct or mirror`, i.e. only the `G`
side, and never checks `s0 <= L-q-1`. That side is automatic here: from
`G >= 5q+1` and `L > 5(G+q)/6` one gets `L-q-1 > (5G-q)/6-1 >= (G-1)/2`
(since `2G >= q+3`), while `direct` gives `s0 <= (G-q+delta)/2 <= (G-1)/2`
and `mirror` gives `s0(G-k) <= k-q < (G-1)/2`. My audit verifier checks the
`L` side at every covered instance: `0` failures. No false count results.

## 4. Item 2: NONORBIT-S0, `c = 2`/`c = 3`, and the refuted routes

- `NONORBIT-S0` (`S0(q,rho,k) <= q-1` for non-orbit `k >= q`) is labelled
  **OPEN** and is not proved in the note; Lemma NONORBIT-COVER is correctly
  labelled "PROVED, conditional on NONORBIT-S0".
- No whole-`c = 2` closure is claimed: Sec. 2.2 and Sec. 5 keep the middle
  window OPEN and say this "does not close `c = 2`, `O3` or `E16`". The
  short-end statement is the audited one, not a new closure of the leaf.
- `c = 3` is NOT STARTED (Sec. 5, ledger).
- The refuted routes are recorded and unused: `LIMIT-FORCE(1)` false
  (R-O3RZ-1), unrestricted periodicity refuted (R-O3FS-5), rotation
  closure refuted at `q = 6`; `LIMIT-Z` is not used by any proof here, and
  `PERIOD` is used only as the restricted `s >= k` statement. I found no
  use of any of them.

The exact finite evidence is reproduced by my engine: at `q = 2..8`
(`q = 8` deep) the non-orbit `k >= q` maxima are `1,1,2,3,4,5,6` with
`S0 <= q-1` everywhere, the orbit maxima are `4,7,10,13,16,19,22`, and the
witnesses are `S0(6,5,59) = 58` (orbit) and `S0(6,4,59) = 4` (non-orbit).

### R-O3FS2-1 (proof line of Lemma NONORBIT-COVER)

The proof established `G >= 2k >= S0+q+k` and `s0 <= L-q-1`, and then said
"Theorem MID-COVER-S0 applies". Theorem MID-COVER-S0 needs
`s0 <= G-q-k` (and `s0 <= L-q-1`), not `S0 <= G-q-k`. The two lags differ:
at `(q,rho,G,k) = (4,0,21,10)` (in the window, non-orbit, `G = 6q-3`,
admissible `L = 21`) one has `s0 = 12 > 7 = G-q-k`, while `S0(4,0,10) = 2`
so `G >= S0+q+k = 16` and `S0 <= 16 = L-q-1`. So the conclusion is reached
by Theorem LIMIT-REDUCTION at `S0` directly (`LIMIT-FORCE(q,rho,k,S0)` is
the definition of `S0`, and `S0 <= q-1 <= 4q <= L-q-1` since `L >= 5q+1`),
followed by Theorem EFORCE-ROTCLS. I made exactly that edit in
[x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md) §4.3; the lemma's
statement is unchanged. My audit verifier contains the witness
`(4,0,21,10)` as a control: the `s0` hypothesis fails there and the `S0`
reduction holds.

## 5. Item 3: O3/E16, `eps`, axioms

`O3` stays **OPEN** and `E16` stays **OPEN** in the note, the gap-map NOTE
and this audit; no leaf is upgraded and milestone 2 is not declared
complete. The scope is exactly `eps = 1/20` (header and ledger). The branch
diff against `origin/optimal-noisy` is two research documents, one gap-map
NOTE and one stdlib Python verifier -- no Lean file, no `axiom`, no
`sorry`, no `admit`. The new MATHEMATICS is: Theorem MID-COVER-S0 and its
mirror (PROVED from audited imports), Lemma BOUNDARY-S0 (PROVED), Lemma
NONORBIT-COVER (PROVED conditional on the open NONORBIT-S0), plus exact
finite computations and one JUDGEMENT.

## 6. Item 4: the verifier

### 6.1 Packet verifier rerun (pinned, non-vacuous)

Default `OK` (`42,649,139` check calls), `--deep` `OK` (`254,310`),
`--mutate` `4/4`; peak `11,552` KB, matching the note's `11.5` MB and far
below `1.5` GB; the default run takes `33` s, well inside `20` minutes.
Every block failure raises `CheckError` and `main` returns nonzero, counts
are pinned in `PINS`/`DEEP_PINS`, and the comparisons are exact integer
equalities (no substring tests, no floating point). The counts are
non-vacuous: `12,276` covered window instances, `712/712` exact-`S0`
instances, `31,799,804` cover inequalities, and the mutations are rejected
by semantic disagreement, not by an error.

One correctness point in the verifier's `exact_s0`: it uses `eval_limit`,
the definitional `E_s` at the least limit `G`, for every `s >= 1`. This is
right: the limit form is defined for every `s`, while the closed formula is
proved in [x10-o3-period-506.md](x10-o3-period-506.md) §3.1 only for
`s >= k`. My engine follows the same split (formula for `s >= k`,
definition below) and reproduces every pin, including the digest; using the
formula at `s < k` instead gives wrong values (e.g. `S0(6,5,59) = 4`
instead of `58`), which confirms the verifier's choice.

### 6.2 R-O3FS2-2 (block F count convention)

Block F returns `21,173,600`, but that counter charges `3` for every
remainder `t` at `d = 2q, 3q` while only the single inequality
`G >= s0+q+t` is evaluated there (the three `D0`-level conditions `s0 <= 9q`,
`s0 = G-(5D0-8)q`, `s0 <= L-q-1` are checked once per `(q,rho,D0)`). The
actual number of `check` calls in block F is `10,727,493` (my independent
enumeration agrees). The pin itself is exact and reproducible, so I left the
verifier unchanged and clarified the two note sentences (Sec. 6 and the
ledger Evidence) to say "by the verifier's counting convention
(`10,727,493` evaluated)".

### 6.3 Independent audit verifier

[verify_506_x10_o3_forceshort2_audit.py](verify_506_x10_o3_forceshort2_audit.py)
is written from scratch for this audit (no code shared with the packet
verifier; stdlib only; exact integers; no randomness; no floating point in
decisions; `4.0` s and `14.6` MB default, `5.3` s and `15.1` MB `--deep`,
both far below `20` min and `1.5` GB). It uses its own tuple-based
definitional two-arc engine (`#11` pairs counted by explicit loops), the
published limit form for `s >= k`, and the definition at the least limit
`G` for `s < k`. It independently reproduces:

- A: `5208` limit-form equalities (`22008` deep).
- B: `240` exact `S0(q,rho,t)` values (`330` deep), maxima
  `(1,2,3,5,5,9,9,13)` (`(...,13,13)` deep) and digests
  `1101527312327223081` (`2158045671333637497` deep).
- C: `336` exact cases (`504` deep), non-orbit `k < q` maxima
  `(1,1,2,5,4,9)`, non-orbit `k >= q` maxima `(1,1,2,3,4,5)`, orbit maxima
  `(4,7,10,13,16,19)`, witnesses `58` and `4` (deep adds `9`, `6`, `22`).
- D: `57,816` window instances (`115,427` deep), `12,276` covered by
  `S0 <= s0` (`25,382` deep), `0` by MID-COVER, `57,816` interval
  identities, `712/712` exact-`S0` instances; plus the `L` side condition at
  every covered instance, the `k <= 4q-3` bound for `G <= 6q-4`, and the
  pinned strict examples.
- E: `15,899,902` window pairs, i.e. `31,799,804` inequalities, `0`
  violations.
- F: `21,173,600` by the counting convention and `10,727,493` evaluated,
  `0` violations.

## 7. Repairs made

- **R-O3FS2-1 (2026-12-23, proof line, Lemma NONORBIT-COVER):** replaced
  the citation of Theorem MID-COVER-S0 by the direct Theorem
  LIMIT-REDUCTION at `S0` plus Theorem EFORCE-ROTCLS, and removed the now
  unused `s0` from the proof. The lemma statement and its conditionality on
  NONORBIT-S0 are unchanged.
- **R-O3FS2-2 (2026-12-23, expository, block F):** the note's Sec. 6 and
  ledger Evidence now state that `21,173,600` is the verifier's counting
  convention and that `10,727,493` conditions are evaluated. The verifier
  and its pin are unchanged.

After the edits: `python3 docs/research/verify_506_x10_o3_forceshort2.py`,
`--deep` and `--mutate` all `OK`; the audit verifier `OK`
default and `--deep`; `python3 docs/research/verify_506_m2_gap_map.py` ->
`OK: 1689 gap-map checks passed`; `python3 scripts/check-research-docs.py`
-> `research documentation integrity checks passed`.

## 8. Residual risk / not claimed

- `NONORBIT-S0` is a conjecture: finite evidence at `q <= 8`, `k <= 3q`
  only. Lemma NONORBIT-COVER is conditional on it.
- The exact `S0` tables are complete only for the stated finite ranges.
- The middle window `(G-2q+1)/2 < k < (G+2q-1)/2` at `d = q` stays OPEN,
  as do `E-FORCE` for `rho != 0` in general and `ROT-CLS-(1)` for `h >= 2d`.
- Block D of the packet verifier does not check the `L` side condition; it
  is automatic by the arithmetic (Sec. 3.2) and is checked in the audit
  verifier, but the packet verifier alone does not witness it.
- This audit does not re-prove the period packet; it uses its merged audit
  (R-O3PD-1..2) as the record it is.
- `O3`/`E16` remain OPEN. No leaf upgraded. Milestone 2 is not complete.

## 9. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, E16): independent audit of
[x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md) and its verifier on
branch `research/506-s50-o3forceshort2-20261223` at `b38bdb0e`, after the
merged O3-middle audit: is the record reconciliation of Sec. 2.3 and the
`S0 <= s0` arithmetic of Sec. 3 correct, is NONORBIT-S0 kept open, is O3/E16
kept open with exactly `eps = 1/20` and no new axiom, and is the verifier
pinned and non-vacuous with an independent audit verifier?

**Result.** Yes on all four. Record reconciliation supported by the exact
merge chronology (period audit `6af4df39` 09:11 newer than fend
`cb776394` 08:11 and `d8f1a969` 08:40; m2-stat `582b67ec` 06:09), with the
OPEN rows read as stale labels and no gap-map label changed; `s0`
arithmetic, S0-BOUND-MID application, LIMIT-REDUCTION side conditions,
mirror, and Lemma BOUNDARY-S0 all re-derived exactly; NONORBIT-S0 remains
OPEN and no `c = 2` closure, no `c = 3`, no refuted route retried; O3/E16
OPEN, `eps = 1/20`, no Lean/axiom/`sorry`/`admit`; packet verifier rerun OK
with every pin and the independent audit verifier reproduces all of them.
One proof-line repair (R-O3FS2-1) and one count-convention clarification
(R-O3FS2-2).

**Epistemic class.** Audit of analytical proofs plus independent exact
finite computation. The audited note's own classes: Theorem MID-COVER-S0
and mirror (PROVED from audited imports), Lemma BOUNDARY-S0 (PROVED),
Lemma NONORBIT-COVER (PROVED conditional on the OPEN conjecture
NONORBIT-S0), the record reading (JUDGEMENT), the `S0` tables (COMPUTED
exact, finite ranges). This review adds no mathematical result except the
re-derivations and the repair of a proof line.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): exactly
`eps = 1/20`, milestone 2, unknown `h >= L >= 2`, common read length `L`,
estimator knows neither `h` nor `B`, `N_A <= C N*(B,L,delta)`, `O(nL)`; the
audited imports of the `c = 2` chain at their repaired scopes; `5m < 6L`,
`G >= L` (`h >= d`) where the two-arc form is used; `d = q` in Secs. 3-4;
exact integer arithmetic; primitivity and non-orbit only where stated.

**Evidence.** The packet verifier (`OK` default `42,649,139` checks, deep
`254,310`, `4/4` mutations, `11.5` MB), the independent audit verifier
(`OK` default `154,247`, deep `299,821`, `14.6` MB), the re-derivations of
Secs. 3-4, the commit chronology, the gap-map verifier (`1689` checks after
the audit line) and the research-docs check.

**Failed approaches.** None retried. The `s0`-based route inside
Lemma NONORBIT-COVER fails at `(4,0,21,10)` and is replaced by the
`S0`-based reduction; a proof of NONORBIT-S0 was not obtained; the
`G <= 6q-4` window is covered only by the exact `S0` at `q <= 8`; `c = 3`
not started.

**Recommended next packet.** (i) Prove NONORBIT-S0 (or any `k`-uniform
non-orbit `S0 <= q-1` bound), which with the repaired NONORBIT-COVER would
cover every window instance with `G >= 6q-3`; (ii) close the finite
`G <= 6q-4` part per `q`; (iii) only then `c = 3`.

**Branch and commit.** `research/506-s50-o3forceshort2audit-20261223`,
based on `origin/research/506-s50-o3forceshort2-20261223` with
`origin/optimal-noisy` merged; the review, the audit verifier, the two note
repairs and the gap-map AUDIT-STATUS are committed there (signed commit,
`Co-authored-by` per AGENTS.md; see the branch tip for the hash).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3FS2-1 and R-O3FS2-2 (NONORBIT-COVER routed through LIMIT-REDUCTION at `S0`; block-F count convention clarified); O3/E16 remain OPEN.**
