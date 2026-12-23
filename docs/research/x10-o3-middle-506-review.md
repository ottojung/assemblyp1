# Independent audit of x10-o3-middle-506.md (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-23, PASS with repairs R-O3MD-1 to
R-O3MD-3.** The audited target is [x10-o3-middle-506.md](x10-o3-middle-506.md)
and [verify_506_x10_o3_middle.py](verify_506_x10_o3_middle.py) on branch
`origin/research/506-s50-o3middle-20261223` at
`6407657364ba6a64d337b6d887ff2c8f6ac38421` (note commit `d45091b2`, tip
`64076573` = merge with `origin/optimal-noisy` at `6d3a74d8`); this audit is
carried on `research/506-s50-o3middleaudit-20261223`. I did not write the
target. I checked it from scratch, and the audit verifier
[verify_506_x10_o3_middle_audit.py](verify_506_x10_o3_middle_audit.py) shares
no code with the packet verifier.

Documents read before starting, in their repaired/audited forms: the scope
lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
O3/E16 entry of [m2-gap-map-506.md](m2-gap-map-506.md) including its
AUDIT-STATUS lines; [x10-o3-period-506.md](x10-o3-period-506.md) and
[x10-o3-period-506-review.md](x10-o3-period-506-review.md) (R-O3PD-1..2);
[x10-o3-fend-506.md](x10-o3-fend-506.md) and
[x10-o3-fend-506-review.md](x10-o3-fend-506-review.md) (R-O3FD-1);
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) and
[x10-o3-forceshort-506-review.md](x10-o3-forceshort-506-review.md)
(R-O3FS-1..6); and, for the `LIMIT-Z` record, the
[x10-o3-limitz-506.md](x10-o3-limitz-506.md) review (R-O3LZ-1..4),
[x10-o3-revz-506.md](x10-o3-revz-506.md) and
[x10-o3-revz-506-review.md](x10-o3-revz-506-review.md) (R-O3RZ-1..2),
[x10-o3-idcut-506.md](x10-o3-idcut-506.md) (R-O3IC-1..3) and
[x10-o3-force-506.md](x10-o3-force-506.md) with its review (R-O3F-1..4).
Only repaired/audited forms are used.

Scope lock (recalled): #506 milestone 2, exactly `eps = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`.

## Commands run

- `python3 docs/research/verify_506_x10_o3_middle.py` -> `OK` in `2.0` s.
- `python3 docs/research/verify_506_x10_o3_middle.py --deep` -> `OK` in
  `5.4` s.
- `python3 docs/research/verify_506_x10_o3_middle.py --mutate` ->
  `mutations caught: 10/10` in `4.5` s; peak `11.3` MB
  (`RUSAGE_CHILDREN`), matching the note's "about `11` MB".
- `python3 docs/research/verify_506_x10_o3_middle_audit.py` -> `OK` in
  `4.7` s (my independent verifier, default ranges `q <= 6` for A/B/D1,
  `q <= 7` for C, `q <= 8` for the exact `S0` table and witnesses, `q <= 6`
  for E, `q <= 200` for F).
- `python3 docs/research/verify_506_x10_o3_middle_audit.py --mutate` ->
  `mutations caught: 9/9` in `7.3` s; peak `11.5` MB.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Sec. 3 case split exhaustive and each case correctly argued; the S0 bound's use of ID-CUT algebraically correct (slip bookkeeping redone where the note is terse) | **PASS** |
| 2 | LIMIT-Z status conflict of Sec. 1.2 resolved explicitly, consistently with the merged o3-period audit, neither side silently dropped | **PASS with repair R-O3MD-1** |
| 3 | No `c = 2` closure claimed unless proved; no `c = 3` started; no refuted claim retried | **PASS** |
| 4 | O3/E16 remains OPEN; no label or milestone upgrade; exactly `eps = 1/20`; no new axiom/sorry/admit | **PASS with repairs R-O3MD-2, R-O3MD-3** (record-only: branch metadata and two citations; no label change) |
| 5 | Packet verifier rerun with pinned, non-vacuous checks; independent audit verifier provided | **PASS** |

AUDIT-STATUS: <<Independent audit `o3middleaudit-20261223` (2026-12-23), [x10-o3-middle-506-review.md](x10-o3-middle-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_middle_audit.py](verify_506_x10_o3_middle_audit.py), no shared code, standard library only, big-integer pair-histogram engine cross-checked against the naive loop, `OK` in `4.7` s, `--mutate` `9/9`, `11.5` MB peak): item 1 **PASS** (the three-case split of Sec. 3 is re-derived and exhaustive -- the predicates `s <= k-q-1`, `k-q <= s <= k-1`, `s >= k` partition every `s >= 1` -- and every case checks, with `C2_s = 0`; in case A the two effective band ranges are `[G-k, G-s-q-1]` of length `k-s-q` and `[G-k, G-s-1]` of length `k-s`, the substitution `u = a+y+s` runs over all residues and gives `B_s = -RD(s)`, `C3_s = RD(s)`; in case B the first band sum is empty and the reindexing `c = j-q` of `C3` matches `-B_s` under `c = b+s`; in case C both band sums vanish since `s >= k` forces `x+s >= G` and `x+s+q > G-1`; the S0 bound is exact: `s0 = k + ((rho-k) mod q) in [k, q+k-1]`, ID-CUT gives `L_{s0} = -cut_k`, CUT-A-KERNEL gives `minperiod | gcd(q,k) < q` at a primitive `cut_k`-zero, a contradiction, so `LIMIT-FORCE` at `s0` and `S0 <= q+k-1`); item 2 **PASS with repair** R-O3MD-1 (the conflict is real: R-O3LZ-2/R-O3IC-1 and [x10-o3-period-506.md](x10-o3-period-506.md) §5.3 say CONJECTURE, while [x10-o3-revz-506.md](x10-o3-revz-506.md) §4.2 and its merged audit say PROVED, both inclusions; the resolution is that the CONJECTURE labels are stale -- all trace to R-O3LZ-2, written before Theorem REV-Z, and the period audit repeats the period packet's own scope -- and `LIMIT-Z` in full is PROVED, with no gap-map label changed and O3/E16 still OPEN); item 3 **PASS** (no whole-`c=2` closure claimed: the window `(G-2q+1)/2 < k < (G+2q-1)/2` stays OPEN; `c = 3` NOT STARTED; the refuted routes are recorded and unused -- LIMIT-FORCE(1), unrestricted periodicity at `q = 8`, rotation closure at `q = 6`, plain reversal and the set equality `Z_L(k) = Z_L(G-k)`, and the `S0 <= q+rho` bound beyond `k > q+rho` with the exact witness `(8,5,21)`, `S0 = 20 > 13`); item 4 **PASS with repairs** R-O3MD-2, R-O3MD-3 (`O3` and `E16` stay OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, docs and Python only, no Lean and no axiom/sorry/admit; branch metadata and two citations are repaired in the note, no theorem or count changed); item 5 **PASS** (packet verifier rerun default/deep/mutate all `OK` with every pin reproduced by my independent engine -- `A 2544/72000`, `B 27240` with cases `10832/9080/7328`, `C 278/19440/28864`, `D1 8424`, `D` maxima `3q-2` at `q <= 8`, sum `1720`, `k < q` maxima `1,2,3,5,5,9,9`, witnesses `S0(8,5,21) = 20`, `S0(8,4,21) = 4`, `E 214/188604/231040`, `F 1189236`). O3 stays **OPEN**, E16 stays **OPEN**.>>

## 1. Method

- Read the scope lock, the O3/E16 gap-map entry with its AUDIT-STATUS lines,
  the target note and verifier, and the repaired predecessors named in the
  packet (`period` R-O3PD-1..2, `fend` R-O3FD-1, `forceshort` R-O3FS-1..6),
  plus the `LIMIT-Z` record (`limitz` R-O3LZ-1..4, `revz` R-O3RZ-1..2,
  `idcut` R-O3IC-1..3, `force` R-O3F-1..4).
- Re-derived every proof of the target by hand from the definitions and from
  the audited imports at their audited scope: Lemma E-FORM, Lemmas
  C2-VANISH, VANISH-A/B/C, Theorem PREFIX-VANISH, Theorem S0-BOUND-MID,
  Theorem MID-COVER and its mirror, Lemma BOUNDARY-ARITH.
- Wrote the audit verifier from scratch with a different engine and
  reproduced every packet pin that lies in the audited range.
- Reran the packet verifier in default, `--deep` and `--mutate` modes; the
  committed file was not modified.

## 2. Item 1: the case split and the S0 bound

### 2.1 The three-case split

At the locus, `G = rho (mod q)` and `G >= s+q+k`, so Lemma E-ID-BAND applies.
The three predicates `A: s <= k-q-1`, `B: k-q <= s <= k-1`, `C: s >= k`
are disjoint and cover every `s >= 1` (checked arithmetically for
`q <= 30`, `k <= 60`, `s <= 2q+k`, `108750` cases in Block P; `A` is empty
for `k <= q+1` and `B` for `k = 1`, as the note says).

- **C2-VANISH.** `e_{s+j} != 0` would need `s+j >= G-k`, but `j <= q-1`
  gives `s+j <= s+q-1 <= G-k-1`. Correct.
- **VANISH-A** (`1 <= s <= k-q-1`). First band sum: the non-zero pairs have
  `x >= G-k` and `x+s+q >= G-k`, and `x < G-s-q` keeps `x+s+q < G`, so the
  effective range is `[G-k, G-s-q-1]`, of length `k-s-q >= 1`. Second band:
  effective range `[G-k, G-s-1]`, length `k-s`. With `a = G-k-rho = -k
  (mod q)` and `y = x-(G-k)`,
  `B_s = -sum_{y=k-s-q}^{k-s-1} Delta(a+y) Delta(a+y+s)`; the substitution
  `u = a+y+s` runs over `-q, ..., -1` (all residues) and `Delta(a+y) =
  Delta(u-s)`, so with `v = u-s`, `B_s = -sum_v Delta(v) Delta(v+s) =
  -RD(s)`. The `C3` indices lie in `[G-s-q, G-s-1]` with
  `G-s-q >= G-k+1 > G-k`, hence `e = -Delta(j-s-q) = -Delta(j-s)` and
  `C3_s = sum_j Delta(j) Delta(j-s) = RD(-s) = RD(s)` (RD even). This
  redoes the note's slip bookkeeping; every step is correct.
- **VANISH-B** (`k-q <= s <= k-1`). The first band sum needs
  `x < G-s-q <= G-k` together with `x >= G-k`: empty. The second is
  `-sum_{y<k-s} Delta(a+y) Delta(a+y+s)` (nonempty as `s <= k-1`); in `C3`,
  `e_{G-s-q+j} != 0` iff `j >= s+q-k` and `e = -Delta(j-s)`, so
  `C3_s = sum_{j=s+q-k}^{q-1} Delta(j) Delta(j-s)`. Reindexing `C3` by
  `c = j-q` over `[s-k,-1]` and `-B_s` by `b = a+y` over `[-k,-s-1]`, the
  map `c = b+s` identifies both the range and the product. Correct.
- **VANISH-C** (`s >= k`). In the first band sum `x >= G-k` gives
  `x+s+q >= G+q > G-1`, in the second `x+s >= G`, and every `C3` index is
  `<= G-s-1 <= G-k-1`. All three terms vanish. Correct.

My verifier recomputes the band identity from the definitional defect at
`27240` `(p,s)` evaluations (`q <= 6`, every `rho`, `k <= 3q`, every locus
word, `s <= 2q`), with the per-case distribution `A 10832`, `B 9080`,
`C 7328`, all three cases non-empty, `C2_s = 0`, and `E_s = 0` in every
case.

### 2.2 The S0 bound

`s0 := min{s >= k : s = rho (mod q)} = k + ((rho-k) mod q)`, so
`k <= s0 <= k+q-1` and `s0 = rho (mod q)`. Theorem ID-CUT (period note §4,
audited R-O3PD) applies at every `s >= k` in the class and gives
`L_{s0} = -cut_k` as quadratic forms. A primitive `p` with `cut_k(p) = 0`
has `k` as a period (CUT-A-KERNEL, audited: a sum of squares is zero iff
each term is), hence `minperiod(p) | gcd(q,k) < q` because `q ∤ k`, against
`minperiod(p) = q`. Therefore every primitive `p` has `L_{s0}(p) != 0`,
`LIMIT-FORCE(q,rho,k,s0)` holds and `S0(q,rho,k) <= s0 <= q+k-1`. The
algebra is correct, and the side conditions (`s0 >= k`, the class, the
limit regime) are all met. My verifier checks the identity
`L_{s0} = -cut_k` at every word (`8424` evaluations at `q <= 6`) and the
exact `S0` values at `q <= 8` (`D_max = {2:4, 3:7, 4:10, 5:13, 6:16, 7:19,
8:22}` = `3q-2`, sum `1720`, `k < q` maxima `1,2,3,5,5,9,9`, and the two
witnesses `S0(8,5,21) = 20`, `S0(8,4,21) = 4`). This confirms the note's
statement that the bound improves `4k+9q` (difference `3k+8q+1`) and that
the `q+rho` half does not extend past `k > q+rho` (at `(8,5,21)`,
`20 > 13 = q+rho`).

### 2.3 MID-COVER

Re-derived: from `2k <= G-2q+1`, `G >= 2q+2k-1 = S0+q+k` with
`S0 = q+k-1`; from admissibility and `L > 5(G+q)/6`,
`6k <= 3G-6q+3 <= 5G-7q` (the second inequality is `2G >= q+3`, true for
`G >= 5q+1`), so `k <= 5(G+q)/6 - 2q < L-2q`, i.e. `S0 <= L-q-1`. Then
LIMIT-REDUCTION (audited, `d`-free via `L-IND`) gives `E-FORCE` and
EFORCE-ROTCLS (audited R-O3R-3) gives `ROT-CLS-(1)` for every `h`. The
mirror uses `k' = G-k`, non-orbit, in the same range, with REFL (audited,
bijection only, R-O3SH-2) transferring back. Lemma BOUNDARY-ARITH
(`G >= S0+q+k` iff `2k <= G-2q+1`) is exact (`161483` grid checks). The
verifier's definitional Block E finds no primitive `E`-zero or `D`-zero
word at `214` instances (`188604` `E`-scans, `231040` `D`-scans,
`q <= 6`), and the side-condition block F reproduces the packet's
`1189236` checks at `q <= 200`.

## 3. Item 2: the LIMIT-Z status conflict

### 3.1 What each source says

| Source | Label | Exact content |
|---|---|---|
| [x10-o3-limitz-506-review.md](x10-o3-limitz-506-review.md), R-O3LZ-2 | CONJECTURE | the limtz packet keeps `LIMIT-Z` a conjecture; its repair narrows a *prefix-equality* sentence, not `LIMIT-Z` |
| [x10-o3-idcut-506.md](x10-o3-idcut-506.md), R-O3IC-1 | CONJECTURE | "the full `LIMIT-Z` is a CONJECTURE ... only its containment half ... is proved (R-O3LZ-2)" |
| [x10-o3-period-506.md](x10-o3-period-506.md) §5.3, §6 | CONJECTURE | "still a CONJECTURE, R-O3LZ-2"; the period packet reduces it to the prefix reverse inclusion and does not import `LIMIT-Z` |
| [x10-o3-period-506-review.md](x10-o3-period-506-review.md), merged audit | CONJECTURE | repeats the period scope: "LIMIT-Z in full remains a CONJECTURE (tail locus proved; prefix reverse inclusion open)" |
| [x10-o3-revz-506.md](x10-o3-revz-506.md) §4.2, Theorem LIMIT-Z | PROVED | reverse inclusion Theorem REV-Z + containment LIMIT-CONTAIN |
| [x10-o3-revz-506-review.md](x10-o3-revz-506-review.md) §4 item 5, merged audit | PROVED | "Correct. The two inclusions are proved at compatible scopes"; R-O3RZ-1..2 concern other corollaries |
| [m2-gap-map-506.md](m2-gap-map-506.md) O3 paragraph (O3-revz audit) | PROVED | "`LIMIT-Z` is now proved for every `q, rho, k`" |

### 3.2 What is proved

- Reverse inclusion `locus <= zeros({L_s : s >= 1})`: Theorem REV-Z
  (audited) and, independently, Theorem PREFIX-VANISH of the target
  (Sec. 3, re-derived in item 1 above; also checked on the cube for the
  first `2q` forms, including the prefix `s < k`, at `q <= 7`).
- Containment `zeros <= locus`: Corollary LIMIT-CONTAIN (audited,
  R-O3LZ) for `q ∤ k`; for `q | k` the locus is all of `{0,1}^q`.

Hence `LIMIT-Z` in full is **PROVED**. The CONJECTURE labels are stale
bookkeeping, not a mathematical status: each descends from R-O3LZ-2, which
predates Theorem REV-Z, and the period note/audit repeat it while
explicitly not importing `LIMIT-Z`. No source records a doubt or
refutation of `REV-Z`, `DEFECT-LOCUS` or `LIMIT-Z` after the revz audit.

### 3.3 Consistency with the merged o3-period audit

The merged period audit's line is accurate as a statement of the *period
packet*: that packet proved the tail locus and left the prefix reverse
inclusion open, so it could not claim `LIMIT-Z`. It is superseded as a
global status by (i) the earlier merged revz audit, which already confirmed
both inclusions, and (ii) the target's Theorem PREFIX-VANISH, which proves
the very prefix statement the period note named as missing. The repair
R-O3MD-1 records this resolution in the note's Sec. 1.2; no gap-map label
changes, and `O3`/`E16` stay OPEN because `LIMIT-Z` is not a leaf.

## 4. Item 3: claim scope and refuted routes

- **No `c = 2` closure claimed unless proved.** The note claims the middle
  `k` range closed only outside the window (proved in Sec. 5, re-derived in
  item 1), and explicitly keeps the window OPEN; `E-FORCE` for `rho != 0`
  in general and `ROT-CLS-(1)` for `h >= 2d` in general stay OPEN. It does
  not claim O3 complete.
- **No `c = 3` started.** Verdict row 12 is NOT STARTED; no `c = 3`
  statement is used.
- **No refuted claim retried.** `LIMIT-FORCE(1)` is recorded false
  (R-O3RZ-1) and not used: MID-COVER uses `S0 = q+k-1 >= 2 > 1`.
  Unrestricted periodicity at `q = 8` is not used (the note never uses
  Lemma PERIOD; the only periodicity is the definitional `q`-periodicity
  of `p` and `Delta`). Rotation arguments refuted at `q = 6` are not used
  (REFL is the audited reflection bijection, not the rotation reduction).
  Plain reversal and the set equality `Z_L(k) = Z_L(G-k)` are explicitly
  not claimed (REFL as a bijection only). The `S0 <= q+rho` bound is not
  pushed past `k > q+rho`: the exact witness `(8,5,21)` is recorded.
- The audited imports are used at their audited scope in repaired form
  (`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, `E-SYSTEM`, E-FIX, E-ID-BAND,
  M-IND, `L-IND`, ID-CUT, CUT-A-KERNEL, LIMIT-REDUCTION, REFL,
  EFORCE-ROTCLS, LIMIT-CONTAIN).

## 5. Item 4: scope and labels

`O3` and `E16` stay **OPEN** in the verdict table, Sec. 6, the ledger and
the gap map; no leaf is upgraded and milestone 2 is not claimed complete.
Exactly `eps = 1/20` appears; no other noise rate or fixed-`L` extension is
considered. The target branch changes only three files
(`x10-o3-middle-506.md`, `verify_506_x10_o3_middle.py` and two lines of
`m2-gap-map-506.md`), so there is no Lean file and no new `axiom`, `sorry`
or `admit`. The `LIMIT-Z` resolution of item 2 upgrades no gap-map label.

## 6. Item 5: the verifiers

**Packet verifier.** Rerun `OK` default (`2.0` s), `OK --deep` (`5.4` s),
`10/10` mutations (`4.5` s), `11.3` MB peak (note: "about `11` MB"). Every
returned count is compared against `PINS`/`DEEP_PINS`; `check` raises and
`main` returns nonzero on failure; all decisions are exact integer or
bitmask equalities, with no randomness and no floating point. Non-vacuous:
my independent engine reproduces the packet pins in the ranges it checks --
the default `A 2544/72000`, `B 27240` with `10832/9080/7328`,
`C 278/19440/28864`, `D1 8424`, and the deep `D_max {q: 3q-2}` to `q = 8`,
`D_sum 1720`, `D_t_max 1,2,3,5,5,9,9`, witnesses `20` and `4`,
`E 214/188604/231040`, `F 1189236` (the deep `A`, `C` and `D1` counts are
not rerun by my verifier).

**Audit verifier.** [verify_506_x10_o3_middle_audit.py](verify_506_x10_o3_middle_audit.py)
is written from scratch, standard library only, with a different engine:
the circular ordered-pair histogram is a base-`2^width` big-integer product
`A * rev(A)` (cross-checked against the naive double loop on `55968`
coordinates), the normal form is built with plain lists, and no bit-mask
rotation or `popcount` is used. It checks E-FORM (`2544` case-word pairs,
`72000` coordinates), the band identity and three cases (`27240`
evaluations), case exhaustiveness (`108750` arithmetic checks), LIMIT-Z on
the cube including the prefix (`278` cases, `19440` words, `28864` prefix
checks), the `s0` identity and exact `S0` table (`8424` identity
evaluations; maxima, sum and both witnesses as above), definitional
E-FORCE/ROT-CLS-(1) (`214` instances, `188604`/`231040` scans), the
MID-COVER side-condition arithmetic (`1189236` checks) and
BOUNDARY-ARITH (`161483` checks). Nine statement-level mutations are
caught: E-FORM support start and tail sign, case-A target sign, case-B
target, band sign, linear `cut`, `s0` residue, primitive filter, and the
corollary `S0`. Default `OK` in `4.7` s, `--mutate` `9/9` in `7.3` s,
`11.5` MB peak -- far below `1.5` GB and the `20`-minute budget.

## 7. Repairs made

All applied to [x10-o3-middle-506.md](x10-o3-middle-506.md); no theorem,
count or label is changed.

- **R-O3MD-1 (2026-12-23, LIMIT-Z status resolution).** Sec. 1.2 now
  records the explicit resolution of the CONJECTURE/PROVED conflict (item
  2): the CONJECTURE labels are stale, `LIMIT-Z` in full is proved, and no
  gap-map label changes. The summary bullet (1') says the conflict is
  resolved there. The note's original "reported, not resolved" sentence is
  replaced; its table and the reasoning that the CONJECTURE labels descend
  from R-O3LZ-2 are kept.
- **R-O3MD-2 (2026-12-23, metadata).** The header and ledger now record the
  actual target tip `64076573` and that the branch, based on `b7e156a5`,
  also contains a merge with `origin/optimal-noisy` at `6d3a74d8` (the
  note previously named only `b7e156a5`). No mathematical claim changed.
- **R-O3MD-3 (2026-12-23, citation precision).** The `LIMIT-Z` table row
  for the revz review now quotes the verbatim §4 sentence "Correct. The two
  inclusions are proved at compatible scopes" instead of a non-verbatim
  paraphrase in quotation marks, and the short-end sentence in Sec. 5.3 now
  cites Corollary SHORT-FORCE for `d >= 2q` as well as Corollary
  SHORT-CLOSE-ALL at `d = q` (the latter alone does not cover every `d`).

## 8. Residual risk / not claimed

- The three-case split is a hand re-derivation supported by exact finite
  checks over the stated ranges; finite checks are complete only for those
  ranges.
- `LIMIT-CONTAIN` is imported from the audited limtz packet; it is not
  re-audited here. The `LIMIT-Z` resolution relies on that audited
  containment and on the audited REV-Z, and it is independently supported
  by the target's PREFIX-VANISH proof.
- The exact `S0` table is computed for `q <= 8`; `q >= 9` is not computed
  here (the bound `S0 <= q+k-1` is proved for every `q`, not computed).
- `E-FORCE` for `rho != 0` in general, `ROT-CLS-(1)` for `h >= 2d` in
  general, the window and `c = 3` remain OPEN / NOT STARTED.
- O3/E16 remain OPEN. No leaf upgraded. Milestone 2 is not complete.
- No Lean, no axiom/sorry/admit, no general lower bound, no other noise
  rate.

## 9. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'`
on the near-full band `R1`, E16), `c = 2`: independently audit the
O3-middle packet -- the exhaustiveness and correctness of the Sec. 3 case
split of Lemma E-ID-BAND, the algebraic use of ID-CUT in
`S0(q,rho,k) <= q+k-1`, the `LIMIT-Z` status conflict of Sec. 1.2, the
claim scope (no closure not proved, no `c = 3`, no refuted claim retried),
the O3/E16 labels, the noise rate, and the packet verifier, with an
independent audit verifier.

**Result.** PASS with repairs R-O3MD-1 to R-O3MD-3. Sec. 3 is correct and
exhaustive (cases re-derived; `27240` band-identity evaluations), the `S0`
bound is correct (`s0` identity at `8424` evaluations, exact table to
`q = 8`), and the exact maxima `3q-2`, the `k < q` maxima and the two `q = 8`
witnesses reproduce independently. The `LIMIT-Z` conflict is resolved
explicitly: the CONJECTURE labels are stale, and `LIMIT-Z` in full is
proved (audited REV-Z + LIMIT-CONTAIN, independently re-proved here by
PREFIX-VANISH); the merged period audit's line describes only the period
packet's evidence. `O3` and `E16` remain OPEN; the window stays OPEN;
`c = 3` is NOT STARTED.

**Epistemic class.** Independent audit with a from-scratch exact verifier;
analytical re-derivation of the target's proofs; exact finite computations
complete only for the stated ranges; three text repairs (one status
resolution, one metadata, one citation precision). No new theorem.

**Assumptions.** The #506 scope lock; exactly `eps = 1/20`; `5m < 6L`;
binary alphabet in the defect and finite sections; `G >= L` where the
two-arc instance is used; `G = rho (mod q)`; `d = q`; exact arithmetic;
`p` ranges over every binary `q`-periodic word; the audited imports of the
`c = 2` chain at their audited scope.

**Evidence.** This file's re-derivations;
[verify_506_x10_o3_middle_audit.py](verify_506_x10_o3_middle_audit.py)
(`OK` `4.7` s, `--mutate` `9/9`, `11.5` MB peak, no code shared with the
packet verifier); the packet verifier rerun in all three modes.

**Failed approaches.** None new. The target's recorded obstructions stay
in force and are not retried: the locus-only `d = q` junction split,
`LIMIT-FORCE(1)`, unrestricted periodicity, rotation arguments at `q = 6`,
plain reversal and the set equality, the fixed-instance span near `G`, and
the `q+rho` S0 bound beyond its witness.

**Recommended next packet.** (i) The window `(G-2q+1)/2 < k < (G+2q-1)/2`
at `d = q`: a sharper `S0` bound for `k >= q`, or a non-vanishing argument
at `s = G-q-k` / a separator at the lag `s = G-d`. (ii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3middleaudit-20261223`, based on
`origin/research/506-s50-o3middle-20261223` (`64076573`) with
`origin/optimal-noisy` merged; the audit verifier, this review, the note
repairs and the O3/E16 gap-map AUDIT-STATUS are committed there (signed
commit, `Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3MD-1 to R-O3MD-3 (LIMIT-Z status resolved as PROVED with the stale CONJECTURE labels explained, branch metadata updated, two citations made precise; every proof re-derived and every pin in the audited range reproduced by an independent engine; O3/E16 remain OPEN).**
