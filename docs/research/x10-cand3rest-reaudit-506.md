# Independent re-audit of the repaired three-`C` remaining-cases note (#506 milestone 2, exactly `eps = 1/20`, Goal B)

Status: **independent re-audit, PASS with repairs** (three statement-level
repairs: one budget exponent in Theorem 6.2, one case split in the
Theorem 6.3 mode-`P` proof, and one scope qualification of the open set;
plus minor wording/arithmetic repairs). Session 50, 2026-12-13, branch
`research/506-s50-cand3restreaudit-20261213`, based on
`origin/research/506-s50-cand3restfix-20261213` at `3ad05592`. The
re-audited files are [x10-cand3rest-506.md](x10-cand3rest-506.md) and
[verify_506_x10_cand3rest.py](verify_506_x10_cand3rest.py). **This
re-auditor wrote none of them.** The prior independent audit
`docs/research/x10-cand3rest-audit-506.md` (verifier
`verify_506_x10_cand3rest_audit.py`, branch
`origin/research/506-s50-cand3restaudit-20261213` at `3ec10040`) found the
original FAIL and proposed R1-R5; it is an audit record, not an imported
premise. Exactly `eps = 1/20` symmetric substitution; no other noise rate
is considered. No Lean, no manuscript change, no milestone completion, no
general lower bound.

Companion verifier of this re-audit:
[verify_506_x10_cand3rest_reaudit.py](verify_506_x10_cand3rest_reaudit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; **no floating point anywhere**, not even in display; 78
checks, about 32 s). It was written from the definitions, not from the
note's verifier: independent peak-set/enumeration code, independent
`atanh` `ln` brackets, and every exponent inequality checked in the exact
form the theorems need for all `u >= 3` by value at `u = 3` plus a
positive exact slope. It records three `[finding]` lines (the two literal
Corollary 4.6 forms and the Theorem 6.2 displayed tournament exponent);
the corrected forms are checked and pass.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly
`eps = 1/20`; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

Definitions (`C_506`, `H_10`, `N*`, Definition P, Definition V) are from
[composition3-promise-506.md](composition3-promise-506.md) Sections 1,
1.2, 3.2, audited in [composition3-audit-506.md](composition3-audit-506.md).
The note builds on [x10-cand3-506.md](x10-cand3-506.md),
[x10-asym-decoder-506.md](x10-asym-decoder-506.md) and
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md),
all accepted on `origin/optimal-noisy`. I read those accepted notes (and the
other `docs/research/*-506.md` notes in this tree) before re-auditing.

## 1. Verdicts per item

The packet's four items:

| # | Item | Verdict |
|---|---|---|
| 1 | Each of R1-R5 applied exactly as recorded; audit counterexamples excluded by the repaired statements | **PASS** |
| 2 | Repaired Theorems 6.1-6.3 true as stated; all constants for all `L`; uniformity in `delta`, `B`; blindness; `O(nL)`; no new soundness hole from the `|Pk| >= 2` gate or the spectrum check | **PASS with repair** (6.1 PASS; 6.2 PASS with repair P1; 6.3 PASS with repair P2) |
| 3 | The stated open set `R u N` is exactly what is left | **PASS with repair** (exact among three-`C` truths; scope must be stated, P7) |
| 4 | Status honesty and `python3 scripts/check-research-docs.py` | **PASS with repair** (P3-P6, P8; the script passes) |

Detailed verdicts:

| # | Item | Verdict |
|---|---|---|
| 1 | R1: `H_A`, `H_S`, `R` inside `C_506^AC`; `N` the non-`{A,C}` part | **PASS** |
| 2 | R2: `|Pk| >= 2` gate in `out_c3` and `check_c3` mode `P`; Lemma 4.5.1 with `[S] in G` | **PASS** |
| 3 | R3: mode-`P` support argument; mode-`S` `(I-FE)` at `u+2` and `D(g) = Dhat` | **PASS** |
| 4 | R4: Lemma 2.1 third gap, Lemma 4.3 orbits, Lemma 3.2 variance cite, `(I-LAG)` small-`L`, Lemma 4.5.1 hypothesis | **PASS** |
| 5 | R5: `n = 0` guard, mode-`S` capping, payload encodings, deterministic `Dhat` | **PASS** |
| 6 | F1 (`S = (1500,2500,6000)`, `L = 10000`) excluded | **PASS**: it is in `R`, not `H_A`; the gate rejects on the peak event; the singleton-list vacuity is exactly the `[S] in G` hypothesis |
| 7 | F2/F3 and the unrestricted Lemma 2.6 instance excluded | **PASS**: they are in `N`, not `C_506^AC`; Lemmas 2.6, 4.2-cor, 4.3 now carry R1 |
| 8 | Lemma 2.1 (`Pk` identity, disjointness, at most one huge gap) | **PASS with repair P4** (disjointness holds for `L > 2 B0`; the note's clause has no `L` restriction and fails at `L = 2000`) |
| 9 | Lemmas 2.2, 2.3, 2.5 (middle counting; `A x A` exhaustive; `<= 144`/`<= 288`) | **PASS** |
| 10 | Lemma 2.6 + Remark 2.7 (under R1; collapse split) | **PASS** |
| 11 | Lemma 3.1 (exact multiplicity recovery) | **PASS** |
| 12 | Lemma 3.2 (general-`k` rounding event) | **PASS** |
| 13 | Lemma 3.3 + Remark 3.4 (`<= 36`/`<= 72`; mirror) | **PASS** |
| 14 | Lemma 4.1 (mean formula, equal gaps included) | **PASS** |
| 15 | Corollary 4.2 (`P(g) <= 6` under R1) and Lemma 4.3 (`N_3 <= 1` iff rotation under R1) | **PASS** |
| 16 | Lemma 4.4 (tournament concentration, every `L >= 2`) | **PASS** (exact constant `3/133360 >= 1/44500`) |
| 17 | Lemma 4.5.1 (with `[S] in G`) and 4.5.2 | **PASS** |
| 18 | Corollary 4.6 margins | **PASS with repair P5** (two literal constant forms are wrong; the correct ones are the verifier's) |
| 19 | Branch specification `out_c3`/`check_c3`; blindness to `h`, `B` | **PASS with remark P6** (the "abstains on all of `R`" prose is peak-event-only) |
| 20 | Lemma 5.1 (worst-case `O(nL)`; absolute constants `L1`, `B0`, `288`, `72`) | **PASS** |
| 21 | Theorem 6.1 (`(P-complete)` on `H_A`, `N_A <= 4*10^13 N*`) | **PASS** |
| 22 | Theorem 6.2 (`(P-complete)` on `H_S`) | **PASS with repair P1** (tournament exponent display and budget sum) |
| 23 | Theorem 6.3 (slice `(P-sound)` for every `S in C_506`, `C_0 = 4*10^13`) | **PASS with repair P2** (peak event only under `|C_S| = 3`; wording P3) |
| 24 | Corollary 6.4 (combined) | **PASS with repair P8** (`H_bnd` at `L = 5000` lies in `H_S`, not `H_A`) |
| 25 | Corollary 7.1 cases (i)-(iv), `R_ii`, `R_iii = R` | **PASS** |
| 26 | Uniformity in `B >= L` and `0 < delta <= 1/8`; blindness to `h`, `B` | **PASS at branch level**: `delta = 2^-u`, `u >= 3`, and `N*` monotone in `B`; the general-`delta` conversion is the composition's, as the note says |
| 27 | Status honesty | **PASS with repairs P6-P8** |

## 2. Findings

### 2.1 P1 (repair): Theorem 6.2's tournament exponent and budget sum

The Theorem 6.2 proof says

> Tournament: Lemma 4.5.2 with `m <= 72`, failure
> `<= 71*2exp(-n/(44500L)) <= 2^{-(u+1)}` ... Total failure
> `<= (1/8 + 1/2 + 1/4) 2^-u = 7/8 2^-u <= 2^-u`.

Two things are wrong. The front end is at exponent `u+2`, i.e. `1/4`
(not `1/8`); the tournament bound displayed is `2^{-(u+1)}`, i.e. `1/2`
(not `1/4`). With those terms the sum is `1/4 + 1/2 + 1/2 = 5/4 > 1`, so
the displayed proof does not establish the claim. But the displayed
tournament bound is itself not sharp: at `n >= 2*10^5 L(u+ln L)` and
`m <= 72`,

```
(2*10^5/44500)(u + ln L) >= (u+2) ln 2 + ln 144
```

for every `u >= 3`, `L >= 2` (value at `u = 3` with `ln L >= ln 2`,
positive slope; my verifier `[B]`). Hence the tournament failure is at
most `2^{-(u+2)} = 1/4`, and the total is
`(1/4 + 1/2 + 1/4) 2^-u = 2^-u`. **Exact repair:** replace
`<= 2^{-(u+1)}` by `<= 2^{-(u+2)}` and `(1/8 + 1/2 + 1/4)` by
`(1/4 + 1/2 + 1/4)`. The note's own verifier already checks the corrected
budget `1/4 + 1/2 + 1/4 = 1`, but no line checked the sharp tournament
inequality at `2*10^5`; mine does.

### 2.2 P2 (repair): Theorem 6.3 mode `P`, the peak event at `|C_S| != 3`

The mode-`P` proof says

> Let `E_FE` be the front-end event ... and `E_Pk` the peak event
> `Pk = Pk(S)`; each fails with probability `<= 2^{-(u+2)}` at this scale.

The bound on `E_Pk` is the `(I-LAG)` concentration, whose variance hypothesis
is `|C_S| <= 3`, and the threshold is calibrated for `|C_S| = 3`
(`bg_d = L y0^2 + 6 y0 d0`). For a slice truth with `k = |C_S| != 3` the
threshold is off centre: for `k = 4` a lag outside `D(S)` crosses the
threshold on a deviation of only `2/5 - 2 y0 d0 = 2/5 - 7/225 = 83/225`,
so the failure probability of `E_Pk` is *not* bounded by `2^{-(u+2)}` (the
Bernstein exponent at `n = 4*10^5 L(u+ln L)` is only
`Theta(1/L)` of the needed one). The theorem is nevertheless true, and the
proof is one line short: on `E_FE`, an accepted certificate has
`D(g) = D(S)` with `g` `A`-else and three `C`'s, so the 9-mer count
identity gives `9 k = 27`, i.e. `k = 3`. Hence the bad event splits as

```
bad <= (not E_FE)  u  (E_FE cap bad)  <=  (not E_FE) u (not E_Pk cap {k=3}) u (tournament failure),
```

and the middle term is `<= 2^{-(u+2)}` by `(I-LAG)` applied to the `k = 3`
truths (the set `{k = 3}` is determined by `S`, and the bound holds for
every `S` with `k = 3`). **Exact repair:** add the sentence "`E_Pk` is used
only for the truths with `|C_S| = 3`: if `|C_S| != 3`, acceptance on
`E_FE` is impossible by the 9-mer count identity `9|C_S| = 9|C_g| = 27`,
so `Pr[bad] <= Pr[not E_FE] + Pr[not E_Pk and |C_S| = 3] + Pr[tournament
failure]`." This is a proof repair, not a counterexample: no `S` violates
the theorem statement.

### 2.3 P3-P8 (minor repairs)

- **P3 (wording).** In the Theorem 6.3 proofs, "a non-`A` letter in `S`
  would put a non-`{A,C}` 9-mer in `D(S)`" should read "a letter of `S`
  outside `{A,C}`": `C` is a non-`A` letter but is allowed. Same in mode
  `S` ("support argument"). One-word repair.
- **P4 (Lemma 2.1 scope).** The disjointness clause is stated without an
  `L` restriction. For `L <= 2 B0` it is false: at `L = 2000`, gaps
  `(1000,500,500)` give the displayed sets `{500,1000}` and
  `{1000,1500}`, which intersect in `1000` (my verifier `[S]`). The proof
  itself says "`g = L/2 > B0` when `L > 2B0`". **Exact repair:** state
  disjointness for `L > 2 B0 = 4000`, or move it under the lemma's
  `L > 4000` hypothesis. Every use is at `L > 4000`.
- **P5 (Corollary 4.6 arithmetic).** "`6 y0 d0^2 + 3/10 = 352/1125 < 2/5`"
  is false: `6 y0 d0^2 + 3/10 = 871/2250`. The true statement is
  `2/5 - 6 y0 d0^2 = 352/1125 > 3/10`. Likewise
  "`d0^3 - 6 y0 d0^2 - 3/10 = 44/135 - 3/10 = 7/270`" is false
  (`= 23/54`); the true statement is
  `d0^3 - 6 y0 d0^2 - 2/5 - 3/10 = 44/135 - 3/10 = 7/270 > 0`. The note's
  verifier already checks the corrected forms `[A]`.
- **P6 (R2 prose).** "R2 now excludes it from every mode-`P` output
  (abstention)" (Section 0) and "in mode `P` the branch abstains on all of
  `R`" (Section 7) are true only on the peak event, where the computed `Pk`
  equals `Pk(S)`. Off it a noisy `Pk` can have `>= 2` elements and the gate
  can pass; Theorem 6.3 is what covers those runs. **Exact repair:** say
  "on the peak event, R2 rejects every `R`-truth; it removes `R` from the
  completeness promise", not that it abstains deterministically.
- **P7 (open-set scope).** `R u N` is exactly the complement of
  `H_S u H_A` among **three-`C`** truths; the note's Section 7 says so
  ("cover all three-`C` truths"), but the Section 0 and ledger phrasing
  "the exact open completeness set" omits the scope. Outside three-`C`
  truths (any `k != 3`), this branch also cannot be `(P-complete)`:
  `check_c3` accepts only `g` with exactly three `C`'s, so no rotation of
  an `S` with `k != 3` can ever be returned. **Exact repair:** write
  "exact open completeness set (among three-`C` truths)". This is not a
  flaw in the three-`C` claim; it is a scope qualifier.
- **P8 (Corollary 6.4).** "`H_A` contains ... the whole audited subfamily
  `H_bnd`": `H_bnd` has `L >= 5000`, and at `L = 5000` it lies in `H_S`,
  not `H_A` (`H_A` needs `L > 5000`). **Exact repair:** "`H_S u H_A`
  contains `H_bnd` (`H_S` at `L = 5000`, `H_A` for `L > 5000`)", which is
  what Remark 7.3 already says.

### 2.4 What I could not break: the `|Pk| >= 2` gate and the spectrum check

I looked for a new soundness hole and found none. The case analysis that
closes it (essentially the note's, with P2 made explicit):

- Mode `P`, `S` with `k = 3`.
  - If `|Pk(S)| >= 2` (i.e. `S in H_A`): on `E_FE cap E_Pk` the gate passes,
    Lemma 2.3 puts `[S] in G`, and Lemma 4.5.1 (with `[S] in G`) bounds a
    wrong winner by `m * 2exp(-n/(44500L))`.
  - If `|Pk(S)| <= 1` (i.e. `S in R`): on `E_Pk` the gate rejects.
  - Both cases off `E_Pk`: charged to `Pr[not E_Pk] <= 2^{-(u+2)}`.
- Mode `P`, `S` with `k != 3`: on `E_FE` acceptance is impossible by the
  count identity (P2); off `E_FE` is charged.
- Mode `S`, `L >= 9`: on `E_FE cap E`, acceptance forces `S` `A`-else
  (support) and `k = 3` (Lemma 3.2 event), so `[S] in G` by Lemma 3.3 and
  Lemma 4.5.1 bounds the tournament. Off either event is charged.
- Mode `S`, `L < 9`: on `E_FE` the spectrum is the rotation multiset, so
  `D(g) = D(S)` already forces `g` to be a rotation of `S`.

The gate cannot *create* a hole: it only rejects more. The spectrum check
cannot create one either: it is an extra acceptance condition, and the
support argument plus the count identity are exactly what it supplies.
Its only risk would be completeness (rejecting the truth), and on the good
events `D(g*) = D(S) = Dhat`, so it accepts.

### 2.5 Constants, for all `L`

Every exponent inequality was re-derived independently with exact
`atanh`-series `ln` brackets (my verifier `[B]`), each by value at
`u = 3` with a worst-case `L` and a positive exact slope in `u`:

- front end: `2*10^5(u+ln L) >= 14000(u+2+ln L)` (`ln L >= 0`; slope
  `186000 > 0`) and `4*10^5(u+ln L) >= 14000(u+2+ln L)`;
- peak union at `2*10^5` and `4*10^5`: `L > 5000` gives `ln L > 8`
  (certified `e^8 < 5000`), `ln 2 < 7/10`, `ln 4000 < 9`;
- mode-`S` histogram at `2*10^5` (`2^-u/2`) and `4*10^5` (`2^{-(u+2)}`):
  worst `L = L1` on the right, `L = 2` on the left;
- tournaments: `m <= 288` and `m <= 72` at both scales;
- general-`k` rounding at `4*10^5`: coefficient `3/187505`, checked for
  every `L = 2..L1` with exact brackets;
- gate precision: `2^k > 2^40 L^2` since `k = 2 bit_length(L) + 40` and
  `2^bit_length(L) > L`, so `2*10^5 L 2^-k < 2*10^5/(L 2^40) <=
  2*10^5/2^41 < 1`;
- scale: `N_A <= 2*10^5 L(u+ln L) + 3 <= 4*10^5 L(u+ln L)` and
  `4*10^13 * 10^-8 = 4*10^5`, so `N_A <= 4*10^13 N*` by `(I-X5)`
  (monotone in `B`, lower bound `10^-8 L(u+ln L)`).

The Bernstein coefficients are exact: Lemma 4.4 `(9/100)/(2(2000+4*(3/10)/3))
= 3/133360 >= 1/44500`, general `k` `(4/25)/(2(L1+(2/5)/3)) = 3/187505`.
The rounding margins `-83/196 > -1/2` and `83/196 < 1/2` are exact. The
budgets are `3/4` (6.1), `1` after P1 (6.2), `1` (6.3 mode `P`) and `3/4`
(6.3 mode `S`).

### 2.6 The open set

Within three-`C` truths of `C_506` at `|S| = L`, the four sets
`H_S`, `H_A`, `R`, `N` are pairwise disjoint and cover: `H_S` (`L <= L1`,
`A`-else), `H_A` (`L > L1`, `|Pk| >= 2`, `A`-else), `R` (`L > L1`,
`|Pk| <= 1`, `A`-else), `N` (not `A`-else). So the open set is
`R u N` exactly, with `R` empty for `L <= L1`. `R` is infinite
(Remark 7.2; my `[S]` re-checks the families `x = 9, 1000, 1500` at
`L = 10000` have `L-x-4001` members, all with `Pk = {x}`). The scope
qualifier P7 is the only caveat.

## 3. Exact repairs

Recorded, not applied: this re-audit leaves the author's note and verifier
untouched at `3ad05592` so that the branch under audit stays the single
owner of its files. All repairs are one to three lines.

1. **P1**: Theorem 6.2 proof: `<= 2^{-(u+1)}` -> `<= 2^{-(u+2)}`;
   `(1/8 + 1/2 + 1/4) 2^-u = 7/8 2^-u` -> `(1/4 + 1/2 + 1/4) 2^-u = 2^-u`.
2. **P2**: Theorem 6.3 mode `P` proof: add the `|C_S| = 3` restriction for
   `E_Pk` and the case split quoted in Section 2.2.
3. **P3**: "a non-`A` letter" -> "a letter outside `{A,C}`" (Theorem 6.3
   mode `P` and mode `S` proofs).
4. **P4**: Lemma 2.1: state disjointness for `L > 2 B0` (or under
   `L > 4000`).
5. **P5**: Corollary 4.6: `6 y0 d0^2 + 3/10 = 352/1125 < 2/5` ->
   `2/5 - 6 y0 d0^2 = 352/1125 > 3/10`; `d0^3 - 6 y0 d0^2 - 3/10` ->
   `d0^3 - 6 y0 d0^2 - 2/5 - 3/10`.
6. **P6**: R2 prose: "abstains on all of `R`" -> "on the peak event,
   rejects every `R`-truth; removes `R` from the completeness promise".
7. **P7**: "exact open completeness set" -> "exact open completeness set
   among three-`C` truths".
8. **P8**: Corollary 6.4: "`H_A` contains `H_bnd`" -> "`H_S u H_A`
   contains `H_bnd`".

None of P1-P8 changes a theorem statement, a constant `N_A` or `C_0`, the
`O(nL)` bound, or the open set.

## 4. Finite verifier

`python3 docs/research/verify_506_x10_cand3rest_reaudit.py` - 78 checks,
about 32 s, all passing, 3 recorded findings. Blocks (all exact, no float):
`[A]` constants, margins, Bernstein coefficients, rounding margins, scale;
`[B]` certified `exp`/`ln` brackets and every exponent inequality for all
`u >= 3` (value at `u = 3`, positive slope), the repaired budgets and the
gate precision; `[S]` boundary/full-range sweeps at
`L = 5000, 5001, 6000, 10000` (130k+ triples) for Lemmas 2.1, 2.2, 2.3,
2.6, `R subset (iii)` and the partition, exhaustive `L = 2..120`, the
`L = 2000` disjointness witness, the collapse instance and the
peak-determined families; `[E]` equal bounded gaps, gap `<= 8` at
`L = 5001, 6001, 10000`, collapse words; `[F]` brute-force mean formula at
`L = 5` (all truths) and `L = 6` (two truths) with integer channel weights,
anchoring, and the `P <= 6` census; `[G]` exhaustive `L = 2..8` rotation
forcing, exhaustive `L = 9` count identity and support forcing, `L = 10`
support instances; `[H]` histogram reconstruction and mirror; `[R]` the
exact integer forms of the rounding, peak threshold and tournament
comparisons; `[X]` F1/F2/F3, the unrestricted Lemma 2.6 instance, `N`
disjointness; `[Z]` the `k != 3` count identity and the Theorem 6.2 budget
arithmetic.

Recorded output 2026-12-13:

```
[ok] [A] d0 = 14/15
[ok] [A] d0^3 = 2744/3375
[ok] [A] 6 y0 d0^2 = 98/1125
[ok] [A] soundness margin 2/5 - 6 y0 d0^2 - 3/10 = 29/2250 > 0
[ok] [A] completeness margin d0^3 - 6 y0 d0^2 - 2/5 - 3/10 = 7/270 > 0
[finding] Corollary 4.6 literal '6 y0 d0^2 + 3/10 = 352/1125' is false: 6 y0 d0^2 + 3/10 = 871/2250; 352/1125 is 2/5 - 6 y0 d0^2
[finding] Corollary 4.6 literal 'd0^3 - 6 y0 d0^2 - 3/10 = 7/270' is false: it is 23/54; 7/270 is d0^3 - 6 y0 d0^2 - 2/5 - 3/10
[ok] [A] corrected: 2/5 - 6 y0 d0^2 = 352/1125 > 3/10
[ok] [A] corrected: d0^3 - 6 y0 d0^2 - 2/5 = 44/135 > 3/10
[ok] [A] Lemma 4.4 Bernstein coefficient (M = 4L) = 3/133360
[ok] [A] 3/133360 >= 1/44500 (3*44500 >= 133360)
[ok] [A] general-k rounding Bernstein coefficient = 3/187505
[ok] [A] rounding error 90/196 < 1/2
[ok] [A] k>=4: 1/28 - 90/196 > -1/2
[ok] [A] k<=2: -1/28 + 90/196 < 1/2
[ok] [A] L=2: 3600*bg = L+336, 3600*(bg+2/5) = L+1776
[ok] [A] L=3: 3600*bg = L+336, 3600*(bg+2/5) = L+1776
[ok] [A] L=5000: 3600*bg = L+336, 3600*(bg+2/5) = L+1776
[ok] [A] L=10000: 3600*bg = L+336, 3600*(bg+2/5) = L+1776
[ok] [A] 2*10^5 L(u+lnL) >= 3 at L=2, u=3 (absorbs +3)
[ok] [A] 4*10^13 * 10^-8 = 4*10^5
[ok] [B] e^8 < 5000 (Taylor partial sum + geometric tail)
[ok] [B] e^9 > 6000
[ok] [B] e^10 > 9998
[ok] [B] e^12 > 18000
[ok] [B] 69/100 < ln 2 < 7/10 from the atanh(1/3) series
[ok] [B] front end at 2e5: 2e5(u+lnL) >= 14000(u+2+lnL) (value at u=3, lnL>=0; slope)
[ok] [B] peak union at 2e5: (6/235)2e5(u+lnL) >= (u+2)ln2 + ln4000 (L>5000)
[ok] [B] mode-S histogram at 2e5: (6/235)2e5(u+lnL) >= (u+1)ln2 + ln(2(L1-1))
[ok] [B] tournament m<=288 at 2e5: (2e5/44500)(u+lnL) >= (u+2)ln2 + ln576
[ok] [B] tournament m<=72 at 2e5 (Theorem 6.2 repair): >= (u+2)ln2 + ln144
[ok] [B] general-k rounding at 4e5 for every L=2..L1: (3/187505)4e5(u+lnL) >= (u+2)ln2+ln(2(L-1))
[ok] [B] soundness histogram at 4e5: (6/235)4e5(u+lnL) >= (u+2)ln2 + ln(2(L1-1))
[ok] [B] soundness tournament m<=288 at 4e5: (4e5/44500)(u+lnL) >= (u+1)ln2 + ln576
[ok] [B] soundness tournament m<=72 at 4e5: (4e5/44500)(u+lnL) >= (u+2)ln2 + ln144
[ok] [B] front end at 4e5: 4e5(u+lnL) >= 14000(u+2+lnL) (lnL>=0; u=3; slope)
[ok] [B] L=2: gate precision 2e5 L 2^-k < 1, k=44
[ok] [B] L=3: gate precision 2e5 L 2^-k < 1, k=44
[ok] [B] L=4: gate precision 2e5 L 2^-k < 1, k=46
[ok] [B] L=5: gate precision 2e5 L 2^-k < 1, k=46
[ok] [B] L=7: gate precision 2e5 L 2^-k < 1, k=46
[ok] [B] L=4999: gate precision 2e5 L 2^-k < 1, k=66
[ok] [B] L=5000: gate precision 2e5 L 2^-k < 1, k=66
[ok] [B] L=5001: gate precision 2e5 L 2^-k < 1, k=66
[ok] [B] L=1000000: gate precision 2e5 L 2^-k < 1, k=80
[ok] [B] L=1099511627776: gate precision 2e5 L 2^-k < 1, k=122
[ok] [B] Theorem 6.1 budget 3 * 2^-(u+2) = 3/4 <= 1
[ok] [B] Theorem 6.2 repaired budget 1/4 + 1/2 + 1/4 = 1 (tournament at 2^-(u+2))
[finding] Theorem 6.2 as displayed takes the tournament at 2^-(u+1): 1/4 + 1/2 + 1/2 = 5/4 > 1; the sharp 2^-(u+2) checked above closes the budget
[ok] [B] Theorem 6.3 mode P budget 1/4 + 1/4 + 1/2 = 1
[ok] [B] Theorem 6.3 mode S budget 1/4 + 1/4 + 1/4 = 3/4 <= 1
[ok] [S] Lemma 2.1: Pk identity, disjointness and at most one huge gap on boundary sweeps at L=5000,5001,6000,10000
[ok] [S] Lemma 2.1 scope witness: at L=2000 gaps (1000,500,500) the two displayed sets overlap at 1000 (disjointness needs L > 2*B0)
[ok] [S] L=5000: boundary+full-range sweeps (25135 triples): Lemmas 2.2/2.3/2.6, R subset (iii), partition
[ok] [S] L=5001: boundary+full-range sweeps (25140 triples): Lemmas 2.2/2.3/2.6, R subset (iii), partition
[ok] [S] L=6000: boundary+full-range sweeps (30135 triples): Lemmas 2.2/2.3/2.6, R subset (iii), partition
[ok] [S] L=10000: boundary+full-range sweeps (50135 triples): Lemmas 2.2/2.3/2.6, R subset (iii), partition
[ok] [S] L=2..120 exhaustive: |Pk|>=2 => A x A exhaustive, |A|<=12, |E|<=144 (max |A|=6, max |E|=2)
[ok] [S] collapse L=10000 (1813,6374,1813): Pk={1813}, one middle gap, 2x > B0
[ok] [S] family x=9: all L-x-4001 = 5990 members have Pk={9}
[ok] [S] family x=1000: all L-x-4001 = 4999 members have Pk={1000}
[ok] [S] family x=1500: all L-x-4001 = 4499 members have Pk={1500}
[ok] [E] equal bounded gaps a=b<=1000 at L=5000,5001,10000: Pk={a,2a} and (a,a,L-2a) enumerated
[ok] [E] L=5001,6001,10000 exhaustive: a gap <= 8 with |Pk| <= 1 forces two middle gaps
[ok] [E] collapse (x,x,L-2x), 1000<x<=2000: Pk={x} (R2 abstains on the peak event)
[ok] [E] collapse x=1000: Pk={1000,2000} (H_A)
[ok] [F] brute force 4^L reads at L=5 (all truths) and L=6 (two truths): mean formula for every g and anchoring N_3 in {0,1} iff rotation
[ok] [F] P(g) <= 6 census on primitive A-else three-C truths at L=6,8,10 (max 6)
[ok] [G] L=2..8 exhaustive: equal width-L spectra => same rotation class
[ok] [G] L=9 exhaustive (4^9 words): sum_m count(m) #C(m) = 9|C_S|; no spectrum class mixes an {A,C}-word with a word having G/T
[ok] [G] L=10 instances: an A-else three-C g never shares its 9-mer spectrum with a word carrying G/T
[ok] [H] L=4..12 primitive three-C: directed-distance multiset determines the gap multiset (max 1 <= 36), |supp(M)| <= 6
[ok] [X/F1] old refutation: L=10000 S=(1500,2500,6000), Pk={1500}, singleton E={(1500,1500,7000)} not [S], same 9-mer spectrum; R2 gate now rejects (|Pk|=1)
[ok] [X/F2] old refutation: L=6001 gaps (9,10,5982)+G would be in literal H_A (|Pk|=3) but cannot share an A-else spectrum; R1 excludes it
[ok] [X/F3] old refutation: L=3000 equilateral C-set + G at 1: primitive, N_pair(1000)=3, N3=3 for a non-rotation, E_S singleton; R1 excludes it
[ok] [X] unrestricted Lemma 2.6 refuted: L=6000 equilateral C-set + G: primitive, |Pk|=1, no middle gap; R1 excludes it
[ok] [X] N (non-A-else three-C truths) is disjoint from H_S u H_A u R by definition
[ok] [R] exact integer forms: Nhat rounding = (3600 T - n(L+336))/(3136 n), peak threshold = bg + 2/5, tournament = 2/5
[ok] [Z] k != 3: the 9-mer count identity gives 9|C_S| = 27 = 9|C_g| only for k=3 (Theorem 6.3 mode P case split)
[ok] [Z] Theorem 6.2 with the displayed tournament 2^-(u+1) sums to 5/4 > 1 (repair needed)
[ok] [Z] Theorem 6.2 with the sharp tournament 2^-(u+2) sums to 1

finding: Corollary 4.6 literal '6 y0 d0^2 + 3/10 = 352/1125' is false: 6 y0 d0^2 + 3/10 = 871/2250; 352/1125 is 2/5 - 6 y0 d0^2
finding: Corollary 4.6 literal 'd0^3 - 6 y0 d0^2 - 3/10 = 7/270' is false: it is 23/54; 7/270 is d0^3 - 6 y0 d0^2 - 2/5 - 3/10
finding: Theorem 6.2 as displayed takes the tournament at 2^-(u+1): 1/4 + 1/2 + 1/2 = 5/4 > 1; the sharp 2^-(u+2) checked above closes the budget
OK: all x10-cand3rest re-audit checks passed (78 checks, 3 findings)
```

The note's own verifier was rerun in a fresh process:
`python3 docs/research/verify_506_x10_cand3rest.py` passes 88 checks, in
about 25 s, and its output matches the recorded block in the note's
Section 9 line for line (I diffed them). `python3
scripts/check-research-docs.py` passes on this branch.

## 5. Integration

`git merge-tree --write-tree` checks (no merge into `optimal-noisy` was
made; all are read-only):

- `origin/optimal-noisy` + `origin/research/506-s50-cand3restaudit-20261213`:
  **clean**;
- `origin/optimal-noisy` + this branch: **clean**;
- this branch + the audit branch: **clean**;
- the literal sequential check (audit branch into `optimal-noisy`, then
  this branch) is **not clean**: add/add conflicts in
  `docs/research/x10-cand3rest-506.md` and
  `docs/research/verify_506_x10_cand3rest.py`, because both branches add
  those two files and the merge base lacks them. The conflict is exactly
  the two shared files and is resolved by keeping the repaired (this
  branch's) version, or by merging the audit branch into this branch first
  (clean, checked above). No other path conflicts.

## 6. What remains open (not claimed by the note, not claimed here)

The exact remainder `R` (`A`-else primitive three-`C`, `L > 5000`,
`|Pk| <= 1`: the two-middle-gap core plus collapse words), the non-`A`-else
part `N`, full `(P-sound)` at `B > L`, the `k != 3` part of the slice, Goal
A, and any general lower bound. This re-audit repairs the statement and its
proofs; it does not close `R` and does not promote anything to a milestone.

## Ledger

- **Question.** Independent re-audit of the repaired three-`C` note
  [x10-cand3rest-506.md](x10-cand3rest-506.md) and its verifier at
  `3ad05592` (#506 milestone 2, exactly `eps = 1/20`, Goal B): were R1-R5
  applied exactly, are the repaired Theorems 6.1-6.3 true as stated with
  every constant re-derived for all `L`, is the stated open set exact, and
  is the status honest?
- **Result.** **PASS with repairs.** R1-R5 are applied as recorded and
  F1/F2/F3 plus the unrestricted Lemma 2.6 instance are excluded by the
  repaired statements. Theorem 6.1 passes. Theorem 6.2's proof has a budget
  slip (`2^{-(u+1)}` tournament display; `1/8 + 1/2 + 1/4`), repaired by the
  sharp `2^{-(u+2)}` at `2*10^5`, which my verifier checks exactly; the
  statement is true. Theorem 6.3's mode-`P` proof needs the `|C_S| = 3`
  case split for the peak event; the statement is true. Corollary 4.6 has
  two wrong literal constant forms, Lemma 2.1's disjointness needs
  `L > 2 B0`, and three prose claims need scope fixes (R2 abstention, open
  set, `H_bnd` at `L = 5000`). No new soundness hole was found in the
  `|Pk| >= 2` gate or the spectrum check.
- **Epistemic class.** Independent analytical re-audit with exact finite
  verification. The counterexamples are exact finite instances; the
  judgements that the repaired statements hold are analytical, not kernel
  checks. No Lean result.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `B = L`
  slice for `(P-sound)`; primitive singleton-fibre truths; `n` iid
  uniform-start oriented reads; Definition P/V and `N*` from composition3;
  audited imports at their audited scopes; branch-level `delta = 2^-u`.
- **Evidence.** Sections 2.1-2.6; my verifier (78 exact checks, Section 4);
  the note's verifier rerun (88 checks, output matches); the merge-tree
  checks (Section 5).
- **Failed approaches.** Trying to break the `|Pk| >= 2` gate: for
  `k = 3` the peak event plus Lemma 2.3 always puts `[S]` in `G`, and for
  `k != 3` acceptance is impossible on the front-end event; no
  counterexample. Trying to break the spectrum check: it only adds an
  acceptance condition, and its support/count forcing is exactly what
  handles `N` and `k != 3`; completeness on the good event is immediate.
  Trying to find a counterexample to Lemma 2.6 under R1: the all-small,
  small-small-huge and small-huge cases each force a contradiction or a
  period; none.
- **Recommended next packet.** The author applies P1-P8 (or reads them as
  review comments) and asks for a final merge of the repaired note into
  `optimal-noisy` after resolving the two add/add files in favor of the
  repaired version. Scientifically: the remainder `R` (anchored sparse
  convolution vs a variance lower bound for block aggregation), the
  non-`A`-else part `N`, and full `(P-sound)` at `B > L`.
- **Branch and commit.** Branch `research/506-s50-cand3restreaudit-20261213`,
  based on `origin/research/506-s50-cand3restfix-20261213` at `3ad05592`;
  this note and
  [verify_506_x10_cand3rest_reaudit.py](verify_506_x10_cand3rest_reaudit.py)
  are the only files added; commits signed per AGENTS.md; pushed to origin;
  no merge into `main`; no GitHub post.
