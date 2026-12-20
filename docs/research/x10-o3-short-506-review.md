# Independent audit of x10-o3-short-506.md (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-20, PASS with repairs R-O3SH-1 to
R-O3SH-3.** The audited packet is [x10-o3-short-506.md](x10-o3-short-506.md)
(branch `research/506-s50-o3short-20261220`, `f8dceb71`) with its verifier
[verify_506_x10_o3_short.py](verify_506_x10_o3_short.py) and its O3 gap-map
update. This audit was written from scratch: the verifier
[verify_506_x10_o3_short_audit.py](verify_506_x10_o3_short_audit.py) shares
no code with the packet verifier (bitmask pair-count engine instead of
evaluation vectors and the `C2-DEFECT` formula). The machine is
`billy-dev`; all runs are exact integer arithmetic with no randomness and
no floating point.

The packet is a member of the audited `c = 2` chain. Its imports are used at
the audited scope recorded in the chain (R-O3RZ-1..2, R-O3S0-1..6,
R-O3LZ-1..4, R-O3L-1..6, R-O3F-1..4, R-O3DF-1, R-O3M-1..3, R-O3S-1..5,
R-O3R-1..6 and the eid/base/rotcls repairs). In particular the repaired forms
are the ones used: the exact remainder set `G-k in [1,q-1]` with `q ∤ k`
(R-O3S0-1), the reversal boundary shift `c ≡ -r (mod d)` (R-O3S0-3), the
`S0`-conditioned `E-FORCE`/`ROT-CLS-(1)` range (R-O3RZ-1..2), and the span
statement false for `k` near `G` (R-O3S-5).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem REFL: statement, proof by reflecting the word, no admissibility needed | **PASS** |
| 2 | The zero-set bijections: `480` bijections, `480` set equalities, `0` proper | **PASS** |
| 3 | The short-end instances: `90` with every side condition and separator identity | **PASS** |
| 4 | The `S0(t)` maxima and the `210` range checks | **PASS** |
| 5 | The arithmetic of the remaining step (`S0 <= 4q` would close `d = q`) | **PASS with repair** R-O3SH-1 |
| 6 | The failed approaches are recorded, not used | **PASS with repair** R-O3SH-1 |
| 7 | Scope: O3/E16 OPEN, no leaf upgraded, no new axiom/sorry/admit | **PASS** |
| 8 | The verifier | **PASS with caveats** |
| 9 | The gap-map update | **PASS with repair** R-O3SH-2 (and R-O3SH-3 in the note) |

## 1. Item 1: Theorem REFL (PASS)

**Statement.** For every `q >= 2`, `d = q D0 >= 1`, `G >= 1`, `1 <= k < G`,
`rho = G mod q`, every binary `q`-periodic `p` and every integer `s`,

```
D_s at (G, k, p)  =  D_s at (G, G-k, p'),      p'_j := p_{rho-1-j mod q}.
```

This is the statement of Sec. 2.3, and it is correct.

**The proof.** I re-derived it by hand.

- Lemma W-REFL: `w'_i = p'_{i mod q} = p_{rho-1-i}` and
  `w_{m-1-i} = p_{m-1-i} = p_{rho-1-i}` because `m = G+d ≡ rho (mod q)`
  (`d` is a multiple of `q`). Hence `w' = rev(w)` and `T' = rev(T)`.
- Lemma S-REFL: `S' = rot_G(rev S)` as cyclic words of length `2m`. I checked
  the three ranges of the case analysis (the range `[0,m)` split at `i < d`,
  the range `[m,m+d)` with `i = m+a`, and the range `[m+d,2m)` with
  `i = m+d+u0`). Each is correct: the indices land in the stated pieces of
  `S`, the residue reductions use only `d ≡ 0` and `G ≡ rho (mod q)`, and in
  Case 3 the `(G-1-u0+k) mod G` index is `G-1-W` with `W = (u0+t) mod G`,
  whose residue mod `q` is `rho-1-W`, exactly `p'_W`. The case split is
  complete and disjoint. (A harmless typo: Case 3 writes `G+2d > m+d` where
  `m+d = G+2d`; only `j >= m+d` is used.)
- Defect equality: `n_11(rev W, s) = n_11(W, -s) = n_11(W, s)` for binary
  `W` (pairs at `-s` are the pairs at `s` read backwards) and `n_11` is
  rotation invariant. With `rev(S) = rot_{-G}(S')` and `rev(T) = T'`, both
  `n_11(S,s)` and `n_11(T,s)` are unchanged, so `D_s` is.

**No admissibility.** The proof uses only the normal-form words; no
`5m < 6L`, `G >= L`, primitivity or non-orbit condition enters. The note's
claim (Sec. 2.3) is correct. My verifier additionally checks `64`
inadmissible instances (`G in {1,2,3,4}`, `G < d`, orbit `k`, outside
`5m < 6L`) with the same identity (`A_noadm`).

**Computation.** Block A of my verifier reproduces the packet's family
exactly (`18048` default, `54528` with `--long`), including
`minperiod(p') = minperiod(p)`, and Block B reproduces the definitional
defect equality for **every** `s` on the `2m`-circle (`5408` default,
`54528` long; the packet checks `s = 0..m-1`, which is a complete set of
representatives since `D_{2m-s} = D_s`).

The theorem excludes `k = 0`; the identity also holds there, which is not a
claim of the note.

## 2. Item 2: the zero-set bijections (PASS)

The packet claims `480` zero-set bijections with `480` set equalities and
`0` proper. The family is `q = 2..5`, `d in {q,2q}`, every `rho`,
`G = least G > 5d` with `G = rho (mod q)`, every non-orbit `k != G-k`, and
every admissible `L` (`L` from `max(lmin, q+2)` to `G`, `lmin` the least
admissible length). I reproduce all `480` cases with my own engine
(definitional `E_s` from popcounts, zero sets by least non-vanishing form):
`480` bijections `Z_L(k) = R(Z_L(G-k))`, `480` set equalities
`Z_L(k) = Z_L(G-k)`, `0` proper. The direction checked is the bijection
(`R(Z_L(G-k)) = Z_L(k)`), not the set equality.

The bijection itself is a consequence of Theorem REFL and of
`minperiod(p') = minperiod(p)`; the finite check is a confirmation, not the
proof. The set equality is the audited COMPUTED statement of the O3-s0
packet and is correctly **not** claimed as proved here.

One non-vacuity remark: the two constant words always lie in `Z_L`, so the
`480` nonempty cases are automatic; only `16` of the `480` cases have a zero
set larger than the two constants (`C_rich = 16`), and the set equality is
between identical sets in every case. The evidence is exact but thin, as the
note itself says.

## 3. Item 3: the short-end instances (PASS)

Corollary SHORT-FORCE: with `t = G-k in [1,q-1]`, `q ∤ k`,
`s0 := min{s >= 8q+1 : s = rho (mod q)} <= 9q`, if `s0 <= L-q-1` and
`G >= s0+q+t` then `E-FORCE` holds and `ROT-CLS-(1)` holds for every `h`.

**The chain.** (i) Theorem TAIL-CUT at `d' = 2q` and `s0` gives
`L_{s0}(q,rho,t) = -cut_t` (the hypotheses are `D0 = 2`,
`d' = 2q >= q+t`, `s0 >= 8q+1 = 4d'+1`, `s0 = rho (mod q)`). (ii) At a
primitive `p`, `cut_t(p) = 0` makes `t` a period, so
`minperiod(p) | gcd(q,t) < q` by Lemma CUT-A-KERNEL, a contradiction; hence
`LIMIT-FORCE(q,rho,t,s0)` and `S0(q,rho,t) <= s0`. (iii) LIMIT-REDUCTION at
the non-orbit `t` (`q ∤ t`, `q ∤ k`) with `S0 <= s0 <= L-q-1` and
`G >= s0+q+t >= S0+q+t` gives `E-FORCE` at `(G,t)`. (iv) REFL transfers it
to `(G,k)`. (v) EFORCE-ROTCLS at `(G,t)` gives `ROT-CLS-(1)` (the side
condition `L-q-1 >= 1` holds since `L >= s0+q+1 >= 8q+2`), and REFL
transfers it to `(G,k)` (lag validity is `D_s = 0` for `1 <= s < L`, and the
non-orbit condition is symmetric). Every step is used at its audited scope;
no repaired claim is used in its removed form.

**The instances.** `90` instances: `D0 in {1,2,3}`, `q <= 5`, every `rho`,
every `t in [1,q-1]`, `k = G-t` non-orbit, `L = G` for `D0 = 1` and `L = lmin`
otherwise. My verifier reproduces all `90` with every side condition
(`lmin <= G`, `1 <= k < G`, `t % q != 0`, `s0 <= L-q-1`, `G >= s0+q+t`,
`2q >= q+t`, `G2 >= s0+q+t`, `G2 = rho (mod q)`), the separator identity
`L_{s0}(t) = -cut_t` over every binary `p` at the TAIL-CUT instance, the
instance identity `E_{s0}(k)(p) = -cut_t(p')`, and the absence of a
primitive zero of the full E-system.

**The automatic side conditions.** `G > 5d` is automatic from `5m < 6L`
and `L <= G` (`5(G+d) < 6L <= 6G` gives `5d < G`), so the note's hypothesis
`G > 5d` costs nothing. Then `G_0 = s0 + q(5D0-8)`; at `D0 = 2`
`G_0 = s0+2q >= s0+q+t`, `m >= 12q+1`, `L >= 10q+1`, `L-q-1 >= 9q >= s0`;
at `D0 = 3`, `G_0 >= 15q+1` and `L-q-1 >= 14q`. All exact. The non-vacuous
example `(q,d,rho,G,k) = (4,8,1,41,39)` has `lmin = 41 = L`, `s0 = 33`,
`G = 41 >= 39 = s0+q+t`, as stated.

## 4. Item 4: the `S0(t)` maxima and the `210` range checks (PASS)

**Maxima.** Over `rho` and `1 <= t < q`: `1, 2, 3, 5, 5, 9` for `q = 2..7`
and `9` at `q = 8`. My engine reproduces them (`E = 25` default, `34` with
`--long`, i.e. the maxima `1,2,3,5,5,9,9` at `q = 2..8`), and re-evaluates
every `S0(q,rho,t)` at a second `G` class `G+q` (and at `d = 2q` for
`q <= 4`), always agreeing - independent evidence for S0-FREE and `L-IND`.

**Range checks.** `210` checks: `s0 <= 9q`, the formula
`s0 = 9q` if `rho = 0` else `8q+rho`, `G_0 >= s0+q+t` for `D0 in {2,3}`,
`least_G(q,q,rho) < s0+q+t` at `d = q`, and the `70` covered `d = q` cases.
All reproduced (`F = 210`, covered `70`).

**Caveat.** The pin is the tuple of maxima only, not the individual
`S0(q,rho,t)`: a mutation that replaces `t` by `t+1` in the packet's Block E
survives (`P7` is caught only because `t+1 = q` at `q = 2` makes the search
return `None`). The table is therefore exactly a maximum, as the note
states, not a per-case table.

## 5. Item 5: the arithmetic of the remaining step (PASS with repair R-O3SH-1)

**The closure arithmetic is exact.** If `S0(q,rho,t) <= 4q` were proved for
`t < q`, then at `d = q` with `G >= 5q+t` one gets `G >= S0+q+t` directly,
and `L > 5(G+q)/6 >= 5(5q+1+q)/6 = 5q+5/6` gives `L >= 5q+1`, hence
`L-q-1 >= 4q >= S0`. So `LIMIT-REDUCTION` applies at the remainder and
`E-FORCE` (and `ROT-CLS-(1)`) follow. I checked the implication exactly for
every `q <= 200`, `1 <= t < q` and `5q+t <= G <= 12q` (`17352800` checks in
my verifier). The bound itself is **not** proved and the note does not claim
it; the table only shows it for `q <= 8`.

**The one inaccurate sentence.** Sec. 3.1 says "so no bound on `S0` in terms
of `G` can exist". Literally that is false: `S0 <= G + C` is a `G`-dependent
upper bound for every `C >= 0`. What is true (and is the point) is that no
`G`-dependent bound can satisfy the reduction condition: at the remainder
`G-q-k = t-q <= -1`, so `S0 <= G-q-k` fails for every `S0 >= 1`
(Proposition REMAINDER-UNREACHABLE). The same wording appears in the
introduction bullet (1''), verdict row 7 and the ledger. R-O3SH-1 narrows
all of them to "cannot close the remainder"; the mathematical conclusion
(the first alternative of the packet is excluded) is unchanged.

## 6. Item 6: the failed approaches (PASS with repair R-O3SH-1)

- **Reversal without reflecting the word** (R-O3S0-3): recorded as refuted
  and not retried. The witness is exact: at `q = 3`, `d = 3`, `G = 22`,
  `k = 2`, `p = 100`, `s = 1`, `E_1 = -2` at `k` and `-1` at `G-k` on
  `rev p = 001`. The note's reconciliation (Sec. 2.4) is also exact:
  `p' = rot_{q-rho}(rev p) = p = 100` at `rho = 1`, so Theorem REFL compares
  `k = 2` with `t = 20` at the same word, and `E_1` at `(G-k,p')` is `-2`.
  Accurate.
- **An `S0` bound in terms of `G`**: accurate as a route (see
  R-O3SH-1); the record is kept and the route is not used.
- **The set equality `Z_L(k) = Z_L(G-k)` rather than the bijection**:
  recorded as COMPUTED, not proved, and reproduced `480/480` with `0`
  proper. Accurate.
- **The fixed-instance span certificate at `k` near `G`**: recorded false
  (R-O3S-5) and not retried. Accurate; the span statement is indeed false in
  general for `k` near `G` and open in the remaining range.
- The list of earlier obstructions (no closed form for `L_s`, the
  Fourier/circulant route, the swap symmetry, the per-piece `d`-step proof,
  the low-`E` route, the strong containment, the plain certificate at
  `(4,4,27,25,26)`, the symmetry `D_s = D_{m-s}`) matches the repairs in
  force, and none is used.

## 7. Item 7: scope (PASS)

- `O3` and `E16` stay OPEN; the note upgrades no leaf and does not claim
  milestone 2 complete. The gap-map paragraph ends with the same.
- Exactly `eps = 1/20`; no other noise rate is considered.
- The diff introduces no Lean file, no axiom, `sorry` or `admit`.
- No claim removed by an earlier audit is reintroduced: `LIMIT-FORCE(1)` is
  not used (R-O3RZ-1), the plain reversal is not used (R-O3S0-3), the set
  equality is not claimed proved, the span certificate is not used
  (R-O3S-5), the per-piece `d`-step proof is not used (R-O3L-4), and
  `M-IND`/`D-IND` are used at their audited/proved scope.
- The new sub-range results (`E-FORCE` and `ROT-CLS-(1)` at the short end
  with `d >= 2q`) contradict no merged statement: the general `rho != 0`
  case of `E-FORCE` and the general `h >= 2d` case of `ROT-CLS-(1)` remain
  OPEN.

## 8. Item 8: the verifier (PASS with caveats)

**Rerun (this machine).**

| run | result |
|---|---|
| default | `OK` in `43.6` s: A `18048`, B `4032`, C `480`, C_seteq `480`, C_proper `0`, D `90`, E `25`, F `210` |
| `--mutate` | `OK` in `46.7` s: `8/8` semantic mutations caught |
| `--deep` | `OK` in `82.7` s: A `54528`, E `34` |
| peak memory | `13.5` MB |

The note's timing sentences ("about `65` s", "about `1.5` min", "about
`2.5` min") are slower than what I measure, which is harmless on a loaded
shared machine; the counts are exact.

**Counts pinned and asserted.** `pins` covers every block name, the set of
block names is itself compared, and every value goes through `expect`
(`A`, `B`, `C`, `C_seteq`, `C_proper`, `D`, `E`, `F`, and `M` under
`--mutate`; the deep mode changes `A` and `E`). Block E pins its maxima
tuple inside the block and its sum in `main`.

**Every block failure fatal.** `check` raises `CheckError`, no block catches
anything, `main` returns `0` only after all pins, and the top level catches
`CheckError` and exits `1`. Reading the file confirms there is no other
`except`.

**Exact parsing, not substring.** The verifier parses no text: the only
argument handling is exact membership (`"--mutate" in argv`,
`"--deep" in argv`), and every decision is an integer or tuple equality.

**Not vacuous.** My independent engine reproduces every packet count
(`18048`/`4032`/`480`/`480`/`0`/`90`/`25`/`210`, `54528` and `34` deep) and
every pinned identity. Further mutations of the packet verifier (executed
from temporary copies; the committed file is untouched):

| mutation | result |
|---|---|
| reflection offset `rho` instead of `rho-1` | caught |
| plain reversal (no word rotation) | caught |
| `G`-rotation dropped from `S' = rot_G(rev S)` | caught |
| Block B `s`-loop narrowed to `s = 0` | **survived** |
| separator `cut_k` instead of `cut_t` (at `q <= 5`) | caught |
| Block C primitive check removed | **survived** |
| Block C bijection `Z == RZ2` replaced by the set equality `Z == Z2` | **survived** |
| Block E parameter `t` replaced by `t+1` | caught (`t+1 = q` at `q = 2`) |

So the core semantics are caught, but Block B's `s`-range, Block C's
primitive assertion and Block C's reflection are not pinned by the checks
(the last because the set equality happens to hold in all `480` cases). This
is a caveat on the strength of the verifier, not an error in any checked
statement.

## 9. Item 9: the gap-map update (PASS with repair R-O3SH-2)

The O3-short paragraph states the figures I reproduce (`480/480`, the `S0`
maxima, the reflection formula `p' = rot_{q-rho}(rev p)`, the ranges), is
labelled `UNAUDITED`, and upgrades no label: `E16` stays `OPEN` in the entry
and the tree, and the paragraph ends with "O3 stays OPEN; no leaf upgraded;
milestone 2 not complete". One sentence overstated the result: "This is the
first proof of the symmetry for `L < G`" - in the chain "the symmetry" is
the set equality `Z_L(k) = Z_L(G-k)` (O3-s0 verdict row 8), which is not
proved; what Theorem REFL proves is the bijection `Z_L(G-k) = R(Z_L(k))`.
R-O3SH-2 narrows the sentence (and the paragraph's title phrase, and the
note's title and two summary sentences) to the bijection. An audit paragraph
and the `AUDIT-STATUS` below are appended to the entry.

## 10. Repairs

- **R-O3SH-1** (note Sec. 3.1, intro bullet (1''), verdict row 7, ledger;
  gap-map item 5). "No bound on `S0` in terms of `G` can exist" is narrowed
  to "cannot satisfy the reduction condition at the remainder": `S0` is
  `(q,rho,k)`-only (S0-FREE) and `G-q-k = t-q <= -1` at the remainder, while
  a `G`-dependent upper bound trivially exists.
- **R-O3SH-2** (note title, intro bullet (1), ledger Result, gap-map heading
  and symmetry sentence). "The `k <-> G-k` symmetry is PROVED" is narrowed to
  "the `k <-> G-k` bijection of zero sets is PROVED"; the set equality
  `Z_L(k) = Z_L(G-k)` remains COMPUTED, as the note's Sec. 2.5 states.
- **R-O3SH-3** (note verdict row 9). The `q = 8` entry of the `S0` maxima
  table is produced only by `--deep`, not by the default Block E.

None of the repairs weakens a theorem or a finite count.

## 11. Gap map

The O3-short paragraph is accurate on the reproduced figures after
R-O3SH-2, is labelled `UNAUDITED` (the audit is recorded separately, as the
chain does), and changes no label: `E16` stays `OPEN` and `O3` stays
`OPEN`. The audit paragraph and the `AUDIT-STATUS` below are appended to the
O3 entry.

## 12. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3,
`c = 2`, `q ∤ m`: independently audit the O3-short packet - Theorem REFL
(the `k <-> G-k` reflection), Corollary SHORT-FORCE at the short end, the
`S0(t)` maxima, the range arithmetic, the failed-approach records, the
scope, the verifier and the O3 gap-map update.

**Result.** PASS with repairs R-O3SH-1 to R-O3SH-3. Theorem REFL is correct
(and needs no admissibility), the bijection consequences are correct, the
`480` zero-set bijections with `480` set equalities and `0` proper are
reproduced by an independent engine, all `90` short-end instances hold with
every side condition and separator identity, the maxima
`1,2,3,5,5,9` (`9` at `q = 8`) and the `210` range checks are reproduced, and
the `S0 <= 4q` closure arithmetic is exact (the bound itself is unproved and
unclaimed). The failed approaches are recorded and unused. Three statements
are narrowed (a `G`-bound wording, "symmetry" to the bijection, and the
`q = 8` mode).

**Epistemic class.** Analytical audit with an independent exact computation.

**Assumptions.** The scope lock; exactly `eps = 1/20`; the audited imports
of the `c = 2` chain at their audited scope; exact arithmetic.

**Evidence.** This file's proofs re-derived by hand, the independent verifier
`verify_506_x10_o3_short_audit.py` (default `OK` in `17` s, `--long` `OK` in
`29` s, `--mutate` `OK` in `45` s, `15.3` MB peak), the packet verifier rerun
in all three modes, and the `8` further packet mutations above.

**Failed approaches.** None new; the packet's recorded obstructions stay in
force. The plain-reversal route, the `G`-bound route, the set-equality proof
and the fixed-instance span certificate are not retried.

**Recommended next packet.** (i) Prove `S0(q,rho,t) <= 4q` for `t < q` (or
any bound fitting `L-q-1` at the minimal `L`), which with Theorem REFL
closes `d = q`. (ii) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3shortaudit-20261220`, based on
`origin/research/506-s50-o3short-20261220` (`f8dceb71`, itself based on
`origin/optimal-noisy`); the audit note, the audit verifier and the
gap-map update are committed there (signed per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3SH-1 to R-O3SH-3**
