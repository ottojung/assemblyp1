# Independent audit: x10-o3-kuniform-506 (the exact front period of `L_s`, and no `k`-uniform non-orbit `S0` bound)

Status: **independent audit, 2026-12-23, PASS with repairs R-O3KU-1 to
R-O3KU-3.** The audited target is
[x10-o3-kuniform-506.md](x10-o3-kuniform-506.md) and
[verify_506_x10_o3_kuniform.py](verify_506_x10_o3_kuniform.py) on branch
`research/506-s50-o3kuniform-20261223` at
`1d79f0d437d661e715e8fa58444ff0ae8d487674`. This audit was carried on
`research/506-s50-o3kuniformaudit-20261223`, based on the target branch with
`origin/optimal-noisy` (`4af8df98`) merged in. I did not write the target. I
checked it from scratch.

Scope lock (recalled): #506 milestone 2, exactly `eps = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`.

Documents read before starting, in their repaired/audited forms: the scope
lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
O3/E16 entry of [m2-gap-map-506.md](m2-gap-map-506.md) including its
AUDIT-STATUS lines; [x10-o3-nonorbit-506.md](x10-o3-nonorbit-506.md) and
[x10-o3-nonorbit-506-review.md](x10-o3-nonorbit-506-review.md) (R-O3NO-1);
[x10-o3-forceshort2-506.md](x10-o3-forceshort2-506.md) and
[x10-o3-forceshort2-506-review.md](x10-o3-forceshort2-506-review.md)
(R-O3FS2-1..2); and the target note and verifier. Only repaired/audited
forms were used.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The front multiplier exactness claim is correctly proved (algebra redone, exact data `S0 = k-q+2` at `q = 12`, `rho = 2`) | **PASS** |
| 2 | The note honestly reports that no `k`-uniform `S0` bound is proved and does not present the exact-data suggestion as a theorem | **PASS with repair R-O3KU-2** (a Sec. 6 lower-bound sentence is restricted to the range where it is proved) |
| 3 | No `c = 2` closure claimed, no `c = 3` started, no refuted claim retried | **PASS** |
| 4 | O3/E16 remains OPEN, exactly `eps = 1/20`, no new axiom/`sorry`/`admit` | **PASS** |
| 5 | Packet verifier pinned and non-vacuous, plus an independent audit verifier | **PASS with repairs R-O3KU-1, R-O3KU-3** |

AUDIT-STATUS: <<Independent audit `o3kuniformaudit-20261223` (2026-12-23), [x10-o3-kuniform-506-review.md](x10-o3-kuniform-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_kuniform_audit.py](verify_506_x10_o3_kuniform_audit.py), no shared code, standard library only, own two-arc definitional engine cross-checked against its own re-implementation of E-ID-BAND, `OK` default `63724` checks `1.6` s, `--deep` `OK` `63797`, `--mutate` `5/5`, `13` MB peak): item 1 **PASS** (the six term coefficient multipliers are re-derived and summed exactly -- the first three to `M_tail = a^-1 b (a-1)^2`, the last three to `-(a-1)(b-1)`, the total to `M_front = (a-1)(1-b a^-1)` -- and checked in the ring at `1323` instances; `FRONT-POLY` is reproduced against my own definitional two-arc `E_s` at `15360` instances, `FRONT-PERIOD` at `2064`, `TAIL-POLY` at `16260`; `FRONT-ZERO` is re-proved from `V_j = M_j |hat p(j)|^2` and confirmed by exact cyclotomic divisibility at `3448` cases; the exact data is reproduced by full enumeration: `S0(12,2,k) = 20, 32, 44 = k-q+2` at `k = 30, 42, 54`, `403` primitive with first nonzero lag `20` at `k = 30`, the census `24,24,24,0,0,0` at the `q = 12` pins and `(204,200,4,0)` at `q <= 9`); item 2 **PASS with repair** R-O3KU-2 (`NO-UNIFORM` is a proved refutation, not a bound, `TAIL-G2` is `k`-dependent, and `S0 <= 2q`/`3q-2` are labelled refuted as `k`-uniform statements; but the Sec. 6 sentence "union words have `S0 >= k-q`" asserts an unconditional lower bound that is proved only in the front range `k >= 2q+1` and is false below it at an admissible window instance `(q,d,G,L,k) = (5,5,26,26,9)` with `S0 = 1 < 4 = k-q`; the sentence is restricted, no label changes); item 3 **PASS** (no whole-`c=2` closure -- the middle window stays OPEN -- `c = 3` NOT STARTED, and `LIMIT-FORCE(1)`, unrestricted periodicity, rotation closure and the `q-1` route are recorded and unused; `LIMIT-Z` is not assumed by any proof); item 4 **PASS** (`O3`/`E16` stay **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, and the branch changes only two research documents, one gap-map NOTE and one stdlib verifier -- no Lean, `axiom`, `sorry` or `admit`); item 5 **PASS with repairs** R-O3KU-1, R-O3KU-3 (packet verifier rerun default `OK 88208`, `--deep` `OK 88208`, `--mutate 7/7`; every pin was independently reproduced -- `A 15360`, `B 2064`, `T 58692`, `C (204,200,4,0)` / `(285,273,12,0)`, `C12 6`, `D 6`, `E 288`, `F 11792`, `G (-2,-1)`, `H (20,32,44)` -- but block `T`'s pin was `None` despite the note's claim that every block value is pinned, and the `--mutate` path returned success even with a survivor; both are repaired). `O3` stays **OPEN**, `E16` stays **OPEN**.>>

## 1. Commands run

- `python3 docs/research/verify_506_x10_o3_kuniform.py` -> `OK
  x10-o3-kuniform default 88208 {...}` (2.3 s; after the repairs, again `OK
  88208`).
- `python3 docs/research/verify_506_x10_o3_kuniform.py --deep` -> `OK
  x10-o3-kuniform deep 88208 {'C': (285, 273, 12, 0), ...}`.
- `python3 docs/research/verify_506_x10_o3_kuniform.py --mutate` -> `OK
  x10-o3-kuniform mutate 7/7 m1 m2 m3 m4 m5 m6 m7`.
- `python3 docs/research/verify_506_x10_o3_kuniform_audit.py` -> `OK
  x10-o3-kuniform-audit 63724 {...} 1.6s 13MB`.
- `python3 docs/research/verify_506_x10_o3_kuniform_audit.py --deep` -> `OK
  x10-o3-kuniform-audit 63797 {... 'AU10': (285, 273, 12, 0)} 1.9s 13MB`.
- `python3 docs/research/verify_506_x10_o3_kuniform_audit.py --mutate` ->
  `OK x10-o3-kuniform-audit mutate 5/5 wrong_multiplier front_past_range
  census_without_primitivity s0_off_by_one tail_with_g1`.
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK` before this
  audit's AUDIT-STATUS was appended (re-run after the edit; Sec. 7).
- `python3 scripts/check-research-docs.py` -> `research documentation
  integrity checks passed`.
- `git diff --name-status origin/optimal-noisy...origin/research/506-s50-o3kuniform-20261223`
  -> only `docs/research/m2-gap-map-506.md` (2 lines), the target note and
  the target verifier; no Lean file.

## 2. Item 1: the front multiplier and the exact `S0` data

### 2.1 The six-term algebra, redone

Write `P(x) = sum_a p_a x^a`, `a = x^k`, `b = x^rho`, `W = P P^-` with
`P^- = P(x^-1)`, so `W_s = sum_c p_c p_{c+s}` is palindromic (`W_s =
W_{-s}`). As coefficient functions,
`F(a) = p_{a+k} - p_a` is `F = (a^-1 - 1) P` and
`Delta_a = p_{a+rho} - p_a` is `Delta = (b^-1 - 1) P`.

- `-R(s)`, `R(s) = sum_c F(c)F(c+s) = [x^s] F^- F` gives
  `[x^s] (-(2-a-a^-1)) W`.
- `+X(s)`, `X(t) = sum_c Delta_c F(c+t) = [x^t] Delta^- F` gives
  `[x^s] (a^-1-1)(b-1) W`.
- `-X(rho-s)`: by palindromicity `[x^(rho-s)] V W = [x^(s-rho)] V^- W`, and
  `x^rho ((b^-1-1)(a-1))^- = (1-b)(a-1)`; this is `[x^s] (a-1)(b-1) W`.
- `+X(rho+s-k)`: `[x^s] x^(k-rho)(a^-1-1)(b-1) W`.
- `-RD(s)`, `RD(s) = sum_c Delta_c Delta_{c+s}` gives `[x^s] (b+b^-1-2) W`.
- `+RD(k-s)`: by palindromicity `[x^s] a(2-b-b^-1) W`.

Summing exactly as the note does, in the ring `Z[x,x^-1]/(x^q-1)`:

- the first three terms are `(a+a^-1-2) + (b-1)(a+a^-1-2)
  = b(a+a^-1-2) = a^-1 b (a-1)^2 = M_tail` (using
  `a+a^-1-2 = a^-1(a-1)^2`);
- the last three are `-b^-1(a-1)(b-1) + b^-1(b-1)^2 - a b^-1(b-1)^2
  = -b^-1(a-1)(b-1)(1+(b-1)) = -(a-1)(b-1)`;
- the total is `(a-1)(a^-1 b(a-1) - (b-1)) = (a-1)(1-b a^-1) = M_front`
  `= (x^k-1)(1-x^(rho-k))`.

The only non-trivial input besides the audited FRONT-RD is `W = W^-`, which
holds by the definition `W_s = sum_c p_c p_{c+s}`. The algebra is correct in
general. My verifier block AU1 checks the three grouping identities in the
ring for every `q <= 8`, every `rho` and `k in [1,2q+1]` (`1323` cases), and
AU2 checks the resulting identity against my own definitional two-arc `E_s`
at `15360` instances (`q <= 6`, every word, `rho`, `k in [q+2,2q+2]`,
every front `s`) -- the same count as the packet's block A, obtained with an
engine that shares no code with it.

One detail of the note's proof is easy to miss and is correct: the range of
`B1` reaches past `A = G-k` exactly because `s <= k-q-1`, and it is the
split at `A` (not the false `G-s-q-1 < A` of the earlier nonorbit note,
R-O3NO-1) that the proof uses.

### 2.2 The exact data `S0 = k-q+2`

The note claims `S0(12,2,k) = 20, 32, 44` at `k = 30, 42, 54`, each equal to
`k-q+2`, with the survivor word `403 = 000110010011` attaining it. My block
AU8 recomputes `S0` by full enumeration of the `4092` primitive words of
length `12`, scanning each word's least nonzero lag with the definitional
engine (cap `q+k-1`, the audited S0-BOUND-MID, so a survivor at the cap
raises instead of being miscounted):

| `k` | `S0(12,2,k)` | `k-q+2` |
|---|---|---|
| `30` | `20` | `20` |
| `42` | `32` | `32` |
| `54` | `44` | `44` |

and `403` has first nonzero lag exactly `20` at `k = 30`. The `k = 30` value
also matches the merged audited pin of the O3-nonorbit packet
(`S0(12,2,30) = 20`, R-O3NO-1), so three independently written engines agree.
The value `S0 = k-q+2` is a computed exact statement, not a theorem, and the
note labels it so.

## 3. Item 2: what is (and is not) presented as proved

The note proves a **refutation** of `k`-uniform non-orbit bounds
(Theorem NO-UNIFORM) and a `k`-dependent bound (Corollary TAIL-G2,
`S0 <= k+g_2-1`). It never states a `k`-uniform bound as proved: the header
calls NO-UNIFORM "PROVED HERE with a COMPUTED exact input", the verdict table
lists row 8 as REFUTED and row 10 (`S0 <= G-q-k`) as OPEN, and the exact-data
suggestions `S0 <= 2q` / `S0 <= 3q-2` appear only as refuted uniform
statements or as explicitly unproved suggestions. The logic of NO-UNIFORM is
correct: at `q = 12`, `rho = 2`, `k = 6 (mod 12)`, `k >= 2q+1`, the word
`403` has `V = M_front W = 0` (block C12, reproduced), `V` depends on `k`
only modulo `q`, so FRONT-ZERO plus FRONT-PERIOD give `L_s(403) = 0` for
`1 <= s <= k-q-1`, hence `S0 >= k-q` and `S0` is unbounded in the class.

One claim-precision defect (R-O3KU-2): Sec. 6 said "union words have `S0 >=
k-q`", calling it an "unconditional lower bound". That lower bound comes from
the front period, which needs `k >= 2q+1`; below it the exact values are
smaller. A concrete admissible window instance: `q = 5`, `d = 5`, `G = 26`,
`L = 26`, `k = 9` (`G = rho (mod q)` with `rho = 1`, `G >= 5q+1`,
`5(G+q) = 155 < 156 = 6L`, `L = G`, non-orbit, and
`8.5 < 9 < 17.5` is inside the window) has `S0(5,1,9) = 1 < 4 = k-q`. The
sentence is repaired to "at `k >= 2q+1` union words have `S0 >= k-q`"; no
label, theorem or count changes.

## 4. Item 3: claim scope and refuted routes

- **No `c = 2` closure.** The note keeps the middle window
  `(G-2q+1)/2 < k < (G+2q-1)/2` at `d = q` OPEN (verdict row 12, Sec. 6), the
  `E`-system questions `E-FORCE` (`rho != 0`) and `ROT-CLS-(1)` (`h >= 2d`)
  OPEN (row 13), and says so in the ledger. The new results are partial
  (front/tail identities and a refutation), not a closure.
- **No `c = 3`.** Verdict row 14 and the ledger: NOT STARTED.
- **No refuted claim retried.** `LIMIT-FORCE(1)` (false, R-O3RZ-1),
  unrestricted periodicity (refuted at `q = 8`, R-O3FS-5), rotation closure
  (refuted at `q = 6`) and the `q-1` route (NONORBIT-S0 refuted) are recorded
  in Sec. 1 and the ledger and are not used in any proof. The front period of
  Sec. 3.1 is a restricted statement proved here from FRONT-POLY, not the
  refuted unrestricted one. `LIMIT-Z` is not assumed by any proof; Sec. 3.2
  only notes that Z-UNION stays a conjecture. `REFL`, `EFORCE-ROTCLS`,
  `LIMIT-REDUCTION`, `S0-BOUND-MID` and `ROT-CLS-11` are cited in Sec. 6 as
  context for the remaining route, not as premises of a new theorem.

## 5. Item 4: labels, noise rate and axioms

`O3` and `E16` stay **OPEN** in the note's verdict table, in the gap-map NOTE
(no label changed) and in this audit; no leaf is upgraded and milestone 2 is
not claimed complete. The scope is exactly `eps = 1/20` (header, ledger); no
other noise rate appears. The branch changes only two research documents,
one gap-map NOTE and one standard-library Python verifier -- no Lean file --
and neither the note nor the verifier contains a new `axiom`, `sorry` or
`admit`.

## 6. Item 5: the verifiers

### 6.1 Packet verifier rerun (pinned, non-vacuous)

Default `OK` (`88208` counted checks, 2.3 s), `--deep` `OK` (`88208`, with
`C = (285,273,12,0)`), `--mutate` `7/7`; peak `14.3` MB, far below `1.5` GB
and `20` minutes. Every block failure raises `CheckError` and `main` returns
nonzero, all comparisons are exact integer equalities, and there is no
randomness and no floating point in any decision. The pins are non-vacuous:
each block enumerates genuine instances, and every pin was reproduced by my
independent verifier (Sec. 6.3).

One pinning defect (R-O3KU-1): `PINS["T"]` was `None`, so block `T`'s value
(`58692`) was never compared, although the note says "every block value is
compared with `PINS`/`DEEP_PINS`". It is now pinned.

One robustness defect (R-O3KU-3): the `--mutate` path printed `OK` and
returned `0` even when a mutation survived (it only printed `n/7`). It now
returns nonzero unless all seven are caught.

### 6.2 The mutation set

Seven mutations are run and all are caught: a wrong front multiplier
`(1-b)` instead of `(1-b a^-1)`; the front identity used at `s = k-q+1`
(where it is false, e.g. `(q,rho,k,s,p) = (3,1,7,5,(0,1,1))`); the `q = 12`
census without the primitivity filter; a survivor pin off by one; and the
tail period checked with `g_1` instead of `g_2`. The mutation framework only
records a mutation as caught when it raises `CheckError`, so a survivor would
be visible; with R-O3KU-3 it is now also fatal.

### 6.3 Independent audit verifier

[verify_506_x10_o3_kuniform_audit.py](verify_506_x10_o3_kuniform_audit.py) is
written from scratch for this audit (no code shared with the packet verifier;
standard library only; exact integers; no randomness; no floating point in
decisions; `1.6` s and `13` MB default, `1.9` s `--deep`, far below `20` min
and `1.5` GB). Its reference engine is the **definitional** two-arc defect
`E_s = D_(s+q) - D_s` built literally from `S = w+v+z`, `T = w+w` and circular
`#11` counts at `d = q`, `m = G+q`; it does not use any limit form. A second,
independent engine re-implements the published E-ID-BAND decomposition and is
cross-checked against the definitional one (`11792` comparisons, the same
family and count as the packet's block F). It independently reproduces:

- AU1: `1323` exact ring cases of the six-term front algebra (three grouping
  identities each).
- AU2: `15360` FRONT-POLY evaluations against the definitional `E_s`.
- AU3: `2064` FRONT-PERIOD comparisons.
- AU4: `16260` TAIL-POLY evaluations at `q <= 5`.
- AU5: `11792` two-arc vs E-ID-BAND comparisons.
- AU6: `3448` FRONT-ZERO cases, deciding `hat p(j) = 0` by exact cyclotomic
  divisibility `Phi_(q/gcd(q,j)) | P` (integer polynomial arithmetic, no
  floating point).
- AU7: the `q = 12` census pins `24,24,24` at `(2,30),(2,32),(10,28)` and
  `0,0,0` at `(4,30),(8,30),(6,20)`, `403` primitive and a union word.
- AU8: exact `S0(12,2,k) = 20,32,44` at `k = 30,42,54` by full enumeration,
  and `403`'s first nonzero lag `20` at `k = 30`.
- AU9: `288` tail-periodicity checks at `q = 12`, `rho = 2`, `k = 42` (the
  tail is `g_2 = 4`-periodic and nonzero on each of the `24` union words).
- AU10: the union census `(204,200,4,0)` at `q <= 9` and `(285,273,12,0)` at
  `q <= 10` (`--deep`).
- AU11: `892` witness checks -- the `W`-ambiguity witness
  `(5,2,3,1)`, `00011` vs `00110`, values `(-2,-1)` -- and the first
  deviation boundary (`s = k-q` still equals the front polynomial in the
  scanned range, `s = k-q+1` fails at `(3,1,7,5,011)`).

Its own five mutations (wrong multiplier, front identity past its range,
census without primitivity, an off-by-one `S0` pin, tail period with `g_1`)
are all caught (`5/5`).

## 7. Repairs made

- **R-O3KU-1 (2026-12-23, verifier, [verify_506_x10_o3_kuniform.py](verify_506_x10_o3_kuniform.py)).**
  `PINS["T"]` was `None`; it is now `58692`, so every block value is pinned,
  as the note already claimed. No count or conclusion changes.
- **R-O3KU-2 (2026-12-23, expository, [x10-o3-kuniform-506.md](x10-o3-kuniform-506.md) Sec. 6).**
  The sentence "union words have `S0 >= k-q`" is restricted to `k >= 2q+1`,
  the range where the front period proves it; below it `S0(5,1,9) = 1 < 4`
  at the admissible window instance `(q,d,G,L,k) = (5,5,26,26,9)`. The word
  "unconditional" is dropped. No label changes.
- **R-O3KU-3 (2026-12-23, verifier, [verify_506_x10_o3_kuniform.py](verify_506_x10_o3_kuniform.py)).**
  The `--mutate` path now returns nonzero when fewer than seven mutations are
  caught, instead of printing `OK` regardless.

After the edits: the packet verifier default, `--deep` and `--mutate` all
`OK` (`88208`, `88208`, `7/7`); the audit verifier `OK` default and
`--deep` (`63724`, `63797`) and `5/5` mutations;
`python3 docs/research/verify_506_m2_gap_map.py` prints `OK` and
`python3 scripts/check-research-docs.py` passes.

## 8. Residual risk / not claimed

- The audited imports (`FRONT-FORM`/`FRONT-RD`, `LIMIT-FORM`, `E-ID-BAND`,
  `E-FIX`, `M-IND`, `L-IND`) are used as records at their audited scope;
  this audit does not re-prove them.
- The exact computations are complete only for their stated finite ranges:
  the identities are checked exhaustively at small `q`, and the general
  statements rest on the algebraic proofs, which I re-derived by hand.
- `TAIL-G2` is linear in `k`; it is not a `k`-uniform bound, and none exists
  (NO-UNIFORM). The middle window, `E-FORCE` for `rho != 0` and
  `ROT-CLS-(1)` for `h >= 2d` remain OPEN; `c = 3` is not started.
- `O3`/`E16` remain OPEN. No leaf upgraded. Milestone 2 is not complete.

## 9. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, E16), gap-map entry E16: independent audit of
[x10-o3-kuniform-506.md](x10-o3-kuniform-506.md) and its verifier on branch
`research/506-s50-o3kuniform-20261223` at `1d79f0d4` -- is the front
multiplier exactness correctly proved, is the exact data `S0 = k-q+2`
reproduced, is it honest that no `k`-uniform `S0` bound is proved, is O3/E16
kept open with exactly `eps = 1/20` and no new axiom, and is the verifier
pinned and non-vacuous with an independent audit verifier?

**Result.** Yes on all five items, with three minor repairs. The six-term
algebra is re-derived and correct (`M_tail`, `-(a-1)(b-1)`, `M_front`), with
`W` palindromic the only extra input; FRONT-POLY/FRONT-PERIOD/TAIL-POLY are
reproduced definitionally by my own two-arc engine; FRONT-ZERO is re-proved
from `V_j = M_j |hat p(j)|^2` and confirmed by exact cyclotomic divisibility;
the exact data `S0(12,2,k) = 20,32,44 = k-q+2` at `k = 30,42,54` is reproduced
by full enumeration (the `k = 30` value matching the merged audited pin), as
are the `q = 12` census pins and the `q <= 9` census. NO-UNIFORM is a proved
refutation, not a bound; the exact-data suggestions are not presented as
theorems. No `c = 2` closure, no `c = 3`, no refuted claim retried; O3/E16
OPEN; `eps = 1/20`; no Lean/axiom/`sorry`/`admit`. The packet verifier reruns
with every pin, and the from-scratch audit verifier reproduces every concrete
finite claim.

**Epistemic class.** Audit of analytical proofs plus independent exact finite
computation. The audited note's own classes: FRONT-POLY, FRONT-PERIOD,
FRONT-ZERO, SINGLE-LOCUS, TAIL-SUPPORT and TAIL-G2 (PROVED here from audited
imports), NO-UNIFORM (PROVED here with a COMPUTED exact input), the census
and the exact `S0` values (COMPUTED exact, finite ranges), the middle window
and the `k`-dependent bound (OPEN), `c = 3` (NOT STARTED). This review adds
no mathematical result except the re-derivations and the three repairs.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): exactly
`eps = 1/20`, milestone 2, unknown `h >= L >= 2`, common read length `L`,
estimator knows neither `h` nor `B`, `N_A <= C N*(B,L,delta)`, `O(nL)`; the
audited imports of the `c = 2` chain at their repaired scopes; `5m < 6L`,
`G >= L` (`h >= d`) where the two-arc form is used; `G = rho (mod q)`;
`d = q` in the limit form; exact integer arithmetic; primitivity and
non-orbit only where stated.

**Evidence.** The packet verifier (`OK` default `88208`, deep `88208`, `7/7`
mutations, `14.3` MB), the independent audit verifier (`OK` default `63724`,
deep `63797`, `5/5` mutations, `13` MB), the re-derivations of Secs. 2-5, the
gap-map verifier and the research-docs check.

**Failed approaches.** None retried. `LIMIT-FORCE(1)`, unrestricted
periodicity, rotation closure and the `q-1` route remain recorded and
unused; no `k`-uniform non-orbit `S0` bound exists, and the `k`-dependent
`S0 <= G-q-k` was not obtained; `c = 3` not started.

**Recommended next packet.** (i) A middle-range identity for `E_s`
(`s in [k-q,k-1]`) beyond `W`, or a direct non-vanishing argument at
`s = G-q-k`; (ii) a separator at lag `s = G-d` beyond the proved `h < 2d`
range; (iii) only then `c = 3`.

**Branch and commit.** `research/506-s50-o3kuniformaudit-20261223`, based on
`origin/research/506-s50-o3kuniform-20261223` with `origin/optimal-noisy`
merged; this review, the audit verifier, the three repairs and the gap-map
AUDIT-STATUS are committed there (signed commit, `Co-authored-by` per
AGENTS.md; see the branch tip for the hash).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3KU-1 to R-O3KU-3 (block `T` pinned; the Sec. 6 lower-bound sentence restricted to `k >= 2q+1`, where alone it is proved; the `--mutate` path made fatal on survivors; the front multiplier algebra, the exact front period, the `S0 = k-q+2` data and the no-uniform-bound refutation all check out independently; O3/E16 remain OPEN).**
