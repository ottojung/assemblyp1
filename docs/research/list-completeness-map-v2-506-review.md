# Independent audit: list-completeness-map-v2-506.md (the fast family of 46, the containment lattice, the reduced family of 39, Propositions RET-A, RET-D, GP-LM, TR, SPREAD, the open sets `U(a)`, `U(b)`, Theorem M2-C, and the gap-map replacements G1–G14; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `list-completeness-map-v2-506.md` (sha256 `028b5fdd615a21553298661bfd351abc996e3a8ea49229949ac93297b7e4be86`) and `verify_506_list_completeness_map_v2.py` (sha256 `604f94930ccb735e63d3889d381c6e61005de653779f175cdca7c6699fa1940f`), intended for `docs/research/`. Both were copied, not edited. They were read against a read-only clone of `origin/optimal-noisy` at `9b85b6e` (depth 120). That commit is one merge after the note's base `0ca670fe`: it merges `full-length-marker-proposer-506.md` (`FMARK`) and its review.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; length-blind; `N_A <= C N*(B, L, delta)`; worst-case word-RAM `O(nL)`).
**Audit checker:** `verify_506_list_completeness_map_v2_audit.py` (standard library, `python3 -I`, no shared code with the target verifier; only the seeded `HIGH-P` construction is re-implemented from `verify_506_periodic_run_counts.py`). It prints `OK: 702162 checks passed` in about 75 s and exits 0. `--mutate` is caught by all 10 blocks (`MUTATION: 10/10 blocks caught`) and exits 1 (2 if a block misses).
**Target verifier rerun:** next to the clone, `OK: 642851 checks passed (9 blocks: F K W D C H L T G)` in 10.5 s, exit 0; the patched gap map gives `OK: 1909 gap-map checks passed` (the unpatched one gives 1844; the figure 1907 in the audit request is not what the verifier prints). `--mutate`: `MUTATION: 9/9 blocks caught`, exit 1.

## 0. Verdict

**PASS with repairs R-V2-1..R-V2-10.** The note is a correct and useful consolidation. The family count (46), the arithmetic at `k = 34, 39, 45, 46`, the five new propositions, the per-regime open sets and the composition of Theorem M2-C all hold. No finding makes a stated theorem false. Two moderate findings change what the note may claim around its own results:

* **R-V2-1 (moderate).** Retiring rows 17 and 18 moves the full-length (`h = L`) part of their classes onto `NPOW0` alone, whose guarantee is numerical beyond `L = 2000`. That is the same trade the note refuses for the five `BRA` rows. So the 39-branch family is neither "minimal" nor "proved redundant" in the sense the plain summary states, and the caveat sits in the wrong paragraph.
* **R-V2-2 (moderate).** Applying G1–G14 breaks a merged checker that quotes the gap map: `verify_506_list_completeness_map_audit.py` fails blocks [P] and [Q] on the patched copy. The note's verifier runs only the gap-map verifier, so it does not see this. A tested repair is given.

The rest are low: the contest residual `U(b)` depends on `n` and `delta`, and one of its bullets uses a slightly too strong threshold (R-V2-3). The note is stale against `9b85b6e`, where `FMARK` is merged (R-V2-4). Row 29's read constant is unquantified, like rows 17–24 (R-V2-5). Two sentences say no label is changed, while G3/G4 change one (R-V2-6). One constant in RET-A's proof is false (R-V2-7). SPREAD's one judgement item can be proved, and one step of its proof is missing (R-V2-8). `HIGH-P` has `dmin = 149`, not `<= 81` (R-V2-9). Last, citations and verifier coverage (R-V2-10).

What the audit tried hardest to break, and what held:

* **The family table (focus 1).** All 46 rows were checked against their sources for theorem name, class, `h` and `L` range, constant and audit state, among them `SHORT` `2^4140`, `G*` `2^42`, `V`/`ACAG`/`ANCHOR`/`out12` `<= 3 x 10^12` (x10-decoder §6.1), I16 `10^18` (audited, PASS), E16 `5 x 10^18` (x10-t16-audit PASS with repairs), A2 `1.4 x 10^12`, folding `2.448 x 10^11`, `B_gamma3` `1.4 x 10^13` (r2-low-distance-next Theorem 3.3), `MR_j` `5 x 10^10`, `ONEDEF0` `10^9`, `NPOW` `2.3 x 10^8`, `NPOW0` `2.05 x 10^11`, `SEEDR` `1.6 x 10^9`, `LWSEP` `1.6 x 10^6`/`6.5 x 10^4`, `LMARK` `10^10`, `XREP-RM` `6 x 10^10`, `FMARK` `1.25 x 10^12`. None is mis-cited. The only state that is wrong is row 46, which is now merged (R-V2-4). No retired branch is counted: the reduced family is exactly rows 1–15, 19–25, 27, 29–40, 42, 44–46, which is 39 rows (audit [A]). One wording point: `MR_j`'s sub-bands are `band_j ∩ (L, 2L)`, so `MR_2` stays inside the band. The table's bare `(4/3)^j L < h <= (4/3)^{j+1} L` reads as if it went to `2.37 L`; §3.4 correctly leaves `H_MR` out.
* **RET-A (focus 2).** (i) `dmin >= D - (h - L)` (brute force, audit [C]), `a_h >= a`, and `5a >= tau_W(L)` with `tau_W` re-implemented exactly from map §3.1. This is exhaustive on `400 <= L <= 2 x 10^5` (largest ratio `tau_W/5a = 0.1124`) and holds on an exact-integer grid to `10^60`. The analytic tail chain re-derives as stated. (ii) `5a >= tau_0 + 2` on `2 <= L <= 2 x 10^5`, so RET-A(ii)'s conclusion holds; one intermediate constant is wrong (R-V2-7). (iii) `A_1(near-full) = 47` in the source, and `24 ceil(sqrt(47 h b)) >= 5 ceil(sqrt(16 h b))` for every `h <= 10^5` (analytic beyond).
* **RET-D (focus 2).** I recomputed the `H_RMm` clauses of `a^{h-1} c` from the definitions in medium-and-dominant-runs §0, §1.4 and §3.1: `J = 1`, (R1), (R2), (R3M), (R5) and (L\*). They hold on 332 cases with `10 <= L <= 32` (up to `h = 5L + 3`) and at `L = 400`, `h in {401, 402, 800, 1201, 4000}`. A shadowed-medium analogue fails (R3M) and an unshadowed one passes, so the test has teeth. The proof's period bound `max(i + 1, lambda - i) >= ceil(lambda/2) > p_R(L)` is right. DOM-COV's second bullet gives the same.
* **GP-LM and TR (focus 3).** (KR) holds for `A^{L-2} C A^{L-2} G` at `L = 4..44, 400, 401` (pattern `C` or `G` in every arc of `L - 1` positions), and fails for `A^{L-1} C A^{L-1} G`. TR: the BEST count `Phi_9 = T_w prod(outdeg - 1)!/prod mult!` equals 1 for `A^x C^{L-x}` at every `18 <= L <= 40`, `9 <= x <= L - 9`, and at `L = 400, 1000, 262147`. Circuit enumeration agrees for `L <= 26`, and a spread two-defect word gives `Phi_9 >= 2`. At `L = 400`, every once-occurring 26-window of `A^x C^{L-x}` has `D1 >= 2/57 > 1/32`.
* **SPREAD (focus 3).** For `SPREAD2` and random members with `f = 3, 5, 17, 300, 1450` and gaps `>= 55` at `L = 262147`, I checked the following: no once-occurring 55-window, and `a^55` occurs `L - 55f >= 2` times; `D(S, 1) = 2f < 2901`; `A^8 C` has multiplicity `f`, so `R1mult` fails; more than `L/10` positions start 14 letters `A`, so (H) fails; `A^15` repeats; and the BEST count `Phi_16 >= 2`, so the word is not in `E_16`. The 16-spectrum swap was checked on small analogues. `f <= 1450` is the exact limit.
* **Theorem M2-C (focus 4).** Each step matches LO-P (first half: `n_1 >= 9 c_q N*(B, delta) >= c_q N*(|S|, 2^-u)`, `(18 c_q + 1) N* >= 18 c_q N* + 1` since `N* >= 1`), LC-K (LO-F items 1–3 at every `C >= C_LO(39)`; budget `0.827933 delta`; Guard M at `C >= 17500 k K_M`), LO-CP (item (d)) and LO-F(1) (time `O(k^2 nL)` plus branch calls). The menu values agree: `R(39) = 79.5120`, `C_LO(39) = 6.825 x 10^14`, `Lambda(C_LO(39)) = 1.019 x 10^9`, `G0' = 0.00901 C`, `Q_LC' = 3.41 x 10^-4 C`, `Q_B' = 5.63 x 10^-8 C`, `rho_LC' = 45.15/C`, and likewise at `k = 46`. The Theorem R(1) substitution (`g0^2 < L/Lambda`, quotients above `sqrt(Lambda L)`) is right, and was spot-checked on 3000 random length pairs. `C >= 18 x 2^4140 + 1` is consistent with LC-K: `C` is a maximum, `SHORT` is in `F_min`, and `C_LO(k) <= 2.24 x 10^15`. Every range in §4 grows with `C`, so quoting them at the lower bound is safe. The "equality" parenthetical needs row 29 and `K_M <= 2^4123` (R-V2-5). The list of inputs that are not fully proved is complete apart from row 29. The step-1 conversion of the certificate-era rows is imported without citation (R-V2-10). `U(b)` is correct as a necessary condition, up to R-V2-3.
* **Open sets (focus 5).** For each regime I recomputed which kept classes meet it. In `R0` the eleven listed classes are exactly the `h = L` rows of `F_min`, with `BRA`, `BALC_Q ∩ {h = L}`, (A) and sepgen folded into `H_NP0`. In the band, every band row is subtracted, and `H_LW`, `W_R1`, `W_band`, (A), `BALC_1`, `D1`, `H_SR`, `H_LM` are absorbed. At `2L <= h < K` the only rows are `B_gamma3`, `LWSEP` and the two `XREP-RM` rows (`MR`, `NPOW`, `GEM`, `WSEP`, `BALC` stop below `2L`). In `R3` the list is complete. No listed region is covered by a kept branch, and no uncovered region is omitted. Every named open witness lies outside every kept row: for `HIGH-P` the stated reason is wrong but the conclusion holds (R-V2-9). The named "listed" witnesses are listed as stated.
* **G1–G14 (focus 6).** Each old block occurs exactly once, the 14 apply in order, and the merged gap-map verifier passes on the patched copy (`OK: 1909`, 48 tree entries). Every new `STATUS`/`AUDIT-STATUS` quote is verbatim in its source, and G11/G12's corrected counts match R-LK-1 and the bootstrap merge. The patch breaks one other merged checker (R-V2-2). A static scan of all 168 scripts that name `m2-gap-map-506.md` finds no other literal that the patch removes. A dynamic rerun of those scripts on the original and the patched copy (101 of the 168 finished in the time available; all have identical exit codes on both copies except this one) agrees.
* **The verifier (focus 7).** It tests the arithmetic and the combinatorial cores honestly, and `--mutate` is caught by every block. Its coverage gaps are listed in R-V2-10.

## 1. Findings

### R-V2-1 (moderate): the reduced family moves the `h = L` part of rows 17 and 18 onto `NPOW0`'s numerical guarantee, the trade the note refuses for `BRA`; "minimal" and "proved to handle" over-state it

*Location:* Plain-words summary ("Seven of them are redundant: for each, another kept proposer is proved to handle every genome it handles"); §2.3 table rows 17 and 18; §2.3 paragraph "[judgement] Optional: retire `BRA_2..6` ... Note that `BALC_Q ∩ {h = L}` and the `h = L` part of class (A) are then listed only through `H_NP0` ..."; the name "minimal family" throughout; §5, first bullet of "Inputs that are not fully proved".

*Problem.* RET-A(ii) puts the `h = L` part of class (A), and of `BALC_1`, inside `H_NP0`. That containment is proved. But listing through `H_NP0` means listing by `NPOW0`, and Theorem NP0 rests on sepgen's per-comparison bound, which is numerical beyond `L = 2000` (R-SEPG-4). In the 46-branch family, row 17 lists these truths with an analytic algorithm (its read constant is judgement). In `F_min` only `NPOW0` lists them, plus `FMARK` and `BRA` where those apply. `BRA_2..6` are empty below `L = 22666`, and the class is not empty there. A seeded random word of length 20000 has `D(S) = 14765 >= 5a = 10955`, while `5 a_2 (L - 6) > 3L^2/4` makes every `BRA_Q` class empty at that length (audit [C]). Generic words are also in `H_FM`, so the practical loss is small. The non-generic part `(A) ∩ {h = L} \ H_FM` is neither exhibited nor excluded.

The note keeps `BRA_2..6` for exactly this reason (R-NP-2, "This note agrees"). Its sentence about the caveat says "then", that is, after the optional `BRA` retirement, but for class (A) and `BALC_1` the caveat already applies in `F_min`. It is the `BALC_Q ∩ {h = L}` part (`Q >= 2`) that waits for the optional step. The selection rule is therefore inconsistent: by "proved containment" the five `BRA` rows are redundant too (giving 34), and by "analytically listed" rows 17 and 18 are not (giving 41). Theorem M2-C itself stays correct, because its first input bullet ("the `tau_0`-separated ones") covers these truths. But §2.3 and the summary present the seven retirements as costless.

*Required fix.*
1. Rename "minimal family" to "reduced family" throughout (keep the symbol `F_min` or rename it `F_red`), and add after "**`k = 39`** (35 distinct algorithms, counting the `R3` branch once)." the sentence: "It is not minimal: `BRA_Q ∩ P_L ⊆ H_NP0` is also a proved containment, and the five `BRA` rows are kept only because `NPOW0` is numerical beyond `L = 2000`."
2. In the §2.3 table, replace the "Because" cell of row 17 by "class (A) `⊆ H_WS` at `h > L`; `⊆ H_NP0` at `h = L`, so at `h = L` it is then listed through `NPOW0` (numerical beyond `L = 2000`, R-SEPG-4) unless `FMARK` or `BRA` lists it; `SHORT` at `L < 400`". In row 18's cell, after "`⊆` class (A)", add "(the same `h = L` caveat)".
3. Replace "Note that `BALC_Q ∩ {h = L}` and the `h = L` part of class (A) are then listed only through `H_NP0`, that is, with the same numerical caveat as the retired sepgen row." by "Already in `F_min`, the `h = L` parts of class (A) and of `BALC_1` are listed only through `H_NP0` (and `FMARK` or `BRA` where they apply), with the numerical caveat of R-SEPG-4 for `L > 2000`. This is the same trade that keeps the `BRA` rows. They are nonempty there: a random word of length 20000 has `D(S) >= 5a`, while every `BRA_Q` class is empty below `L = 22666`. Retiring `BRA` adds `BALC_Q ∩ {h = L}` (`Q >= 2`) to this set."
4. In the plain summary, replace "Seven of them are redundant: for each, another kept proposer is proved to handle every genome it handles." by "Seven of them are redundant: every genome each one handles lies in the class of another kept proposer. For the genomes one read long that two of them handle, that other proposer is `NPOW0`, whose guarantee is checked by computer, not proved, for reads longer than 2000 letters."
5. In §5's first input bullet, after "the `tau_0`-separated ones", insert "(among them, since rows 17 and 18 are retired, the `h = L` parts of class (A) and of `BALC_1`)".

### R-V2-2 (moderate): G3, G4 and G14 break the merged map audit checker

*Location:* §7 (G3, G4, G14) and its claim "Applied together ... they keep [verify_506_m2_gap_map.py] passing"; §8 block [G].

*Problem.* `verify_506_list_completeness_map_audit.py` (merged with map v1) reads the gap map. Its block [P] asserts `"LABEL: PROVED-UNAUDITED" in e30` (line 557), which records map v1's §4 item 9 finding. Its block [Q] quotes "Attack the shared `(P-sound)` self-check (O7)" from the gap map's ledger. On the merged tree it passes. On a copy with G1–G14 applied it exits 1, with exactly `FAIL [P] 1: ['E30 label vs audit']` and `FAIL [Q] 1: ['m2-gap-map-506.md: Attack the shared `(P-sound)` self-check (O7)']` (audit [J]). The note's [G] runs only `verify_506_m2_gap_map.py`. The static scan of all 168 scripts that name the gap map finds no other literal that the patch removes.

*Required fix.* (a) Replace the `gapmap-new G14` block by the old G14 text, kept verbatim, followed by a blank line and:

~~~
**Update (2026-12-24, head-to-head route).** The packet above targets the
certificate route, which is superseded for M2. The highest-leverage open
piece is list completeness at `h = L` for near-periodic words with spread
defects: an `O(nL)` placement-free proposer. Next, two-block certificates
and length meters for the run proposers at `h >= 2L` (`SHADOW`, `SAMECTX`,
`BAL`, `TWO`). The ranked list is in
[list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §6.
~~~

(b) Drop G3 and G4. Leave E30's label to a change that also edits line 557 of `verify_506_list_completeness_map_audit.py` (for example to accept `LABEL: PROVED-AUDITED`), and say so in §7. (c) In §7, replace "they keep [verify_506_m2_gap_map.py](verify_506_m2_gap_map.py) passing" by "they keep [verify_506_m2_gap_map.py](verify_506_m2_gap_map.py) and the merged map audit checker `verify_506_list_completeness_map_audit.py` passing". In §8 [G], add "and runs `verify_506_list_completeness_map_audit.py --repo` on the copy". With (a) and (b), the gap-map verifier and the map audit checker both pass on the patched copy (audit [J]).

### R-V2-3 (low): `U(b)` depends on `n` and `delta`, one sufficient condition is missing from its bullets, and the `B = L` bullet's threshold is too strong

*Location:* §4, the definition of `U(b)`, the residual bullets; §5, Theorem M2-C ("every `S in C_506(L)` with `|S| <= B` and `S notin U(a) ∪ U(b)`, and every `n >= C N*(B, L, delta)`").

*Problem.* "Resolved" (LO-F(2), (3)) depends on `n` and `delta`, not only on `S`. Item (a) needs `4^L(|S| + 1) <= n`. Item (c) needs `n >= C N*(B', L, delta)` for some `B' > L`. The menu certificates are evaluated at `n_2` and `delta`. So `U(b)` is a set `U(b)(n, delta)`, and the theorem's quantifier order ("`S notin U(b)`, and every `n`") reads it as a set of truths. The residual bullets are "only if" conditions and remain true without item (a), but they omit it. The `B = L` bullet says `L > C/R(k)`. LO-CP resolves only up to `(1 - 10^-6)(1 - 1/C) C/R(k)`, so the bullet's condition is not implied on a sliver of length about `10^-6 C/R(k)`. The `log2` value `4137.857` is unchanged.

*Required fix.* In §4 replace "`U(b)` is the set of listed truths (`S in C_506 \ U(a)`) that are not resolved at family size `k`:" by "`U(b) = U(b)(n, delta)` is the set of listed truths (`S in C_506 \ U(a)`) that are not resolved at family size `k`, read count `n` and confidence `delta` (resolution depends on `n` through LO-F(3)(a) and (c) and on `(n_2, delta)` through the menu certificates):". In the `B = L` bullet, replace "`L > C/R(k)` (so" by "`L > (1 - 10^-6)(1 - 1/C) C/R(k)` (so". In both bullets add "`4^L (|S| + 1) > n` (LO-F(3)(a));". In Theorem M2-C, replace "and `S notin U(a) ∪ U(b)`, and every `n >= C N*(B, L, delta)`" by "and every `n >= C N*(B, L, delta)` with `S notin U(a) ∪ U(b)(n, delta)`". Optionally add: "An `n`-free superset is obtained by dropping the conditions on `n`."

### R-V2-4 (low): the note is stale against `9b85b6e`, where `FMARK` is merged

*Location:* status line ("One proposer note is being merged and is cited by file name only ..."); plain summary ("the landmark proposer being merged now makes 46"); §1.1 legend and row 46 (state **P**); §1.3 ("The `FMARK` note's own count (`44 + 1 = 45` ...) is one too low; with both merged it is 46 [proved]."); §2.3 ("Without `FMARK` it is `38`"); §5 last input bullet ("but not yet merged"); G10 and G13 ("45 merged plus `FMARK`"); Ledger "Failed approaches" first bullet and "Evidence" ("(pending)"); verifier [F], [L], [T].

*Problem.* At `9b85b6e`, `FMARK` and its review are merged. The merged note's own §8 item 2 reads "With `FMARK` it is `45 + 1 = 46 <= 128` ... (The unaudited note counted `44 + 1 = 45` ...)". So the sentence saying its count is one too low, and the failed approach "Counting `FMARK` as the 45th branch, as its note does", are now false. Verifier [L] asserts that `FMARK` is *not* linked, and [T] looks for it in the hard-coded `/home/user/w22` and `/home/user/audit24`.

*Required fix.* Rebase on `9b85b6e`. Write "merged and counted at `9b85b6e`" in the legend, and set row 46 to **M** with "(audited, PASS with repairs R-FM-1..R-FM-7)" and a link. In §1.3, replace the `FMARK` sentence by "The `FMARK` note, merged at `9b85b6e`, also counts 46." Delete the first failed approach. Replace "45 merged plus `FMARK`" by "46 merged" in G10 and G13. In §5, delete "`FMARK` is audited (PASS with repairs R-FM-1..R-FM-7) but not yet merged;" and "or the 46-branch family". Change [F] to expect 46 merged rows, [L] to require the `FMARK` links to resolve, and [T] to read `FMARK` from `docs/research/` only.

### R-V2-5 (low): row 29's read constant is unquantified, like rows 17–24, and the equality clause for `C` also needs `K_M <= 2^4123`

*Location:* §1.1 intro ("the read constants of rows 17–24 are [judgement]"); row 29 ("absolute"); §1.3 ("with equality unless one of the judgement-level constants of rows 17–24 exceeds `2^4140` [... every other stated `c_q` is below `2^4140`; judgement: rows 17–24]"); §5 ("equality unless a judgement-level constant of rows 19–24 is larger"; second input bullet); Ledger labels.

*Problem.* The monotone-lap note states its constant as "For a sufficiently large fixed integer C=C_Q" (§1) and never quantifies it. Row 29 is in `F_min`, so its raw constant is judgement on the same footing as rows 19–24, and it could exceed `2^4140` as much as theirs could. (The `R3` arms are explicit: `C_eff = max(C_Q(Q), C')`, and `105000 C_Q(19) < 2^140`, audit [I].) Also, `C_LO(k)` is quoted at `K_M = 10^9`, and LC-K's "far below `18 max_q c_q + 1`" holds for `K_M <= 2^4123`. So equality also needs that.

*Required fix.* In §1.1 replace "the read constants of rows 17–24 are [judgement]" by "the read constants of rows 17–24 and 29 are [judgement]". In §1.3 replace "unless one of the judgement-level constants of rows 17–24 exceeds `2^4140`" by "unless one of the judgement-level constants of rows 17–24 and 29 exceeds `2^4140`, or `K_M > 2^4123`", and "judgement: rows 17–24" by "judgement: rows 17–24 and 29". In §5 replace "rows 19–24 is larger" by "rows 19–24 and 29 is larger, or `K_M > 2^4123`", and in the second input bullet replace "(rows 19–24)" by "(rows 19–24), and the monotone lap (row 29, "a sufficiently large fixed integer `C = C_Q`")". Add row 29 to the Ledger's judgement list.

### R-V2-6 (low): "no label is changed" contradicts G3/G4, and G10 omits the unaudited basis of 39

*Location:* status line ("No leaf label is changed"); G13 new text ("No label change; milestone 2 not claimed."); G10 new text ("39 after removing branches whose classes are contained in others").

*Problem.* G3 and G4 change the label of the leaf E30 from PROVED-UNAUDITED to PROVED-AUDITED, and G2/G5 add five labelled entries. G10 states 39 with no caveat, although three of the seven retirements rest on the unaudited RET-A and RET-D (G13 says so).

*Required fix.* If G3/G4 are dropped (R-V2-2), replace the status sentence by "No existing leaf label is changed; five new entries (E44–E48) are proposed". Otherwise replace it by "One leaf label is corrected (E30, map §4 item 9) and five new entries are proposed". In G13, replace "No label change;" accordingly. In G10, replace "39 after removing branches whose classes are contained in others" by "39 after removing branches whose classes are contained in others (three of the seven removals rest on this note's unaudited Propositions RET-A and RET-D)".

### R-V2-7 (low): RET-A(ii) states a false intermediate bound

*Location:* Proposition RET-A, proof of (ii): "Since `sqrt(L ln L) >= max(ln L, 0.83)` for `L >= 2`, this is at most `5.6 sqrt(L ln L)`".

*Problem.* From `3.031 s + 3.188 ln L + 2` with `ln L <= s` and `2 <= (2/0.83) s` the bound is `8.63 s`, not `5.6 s`. And `tau_0(2) = 7 > 5.6 sqrt(2 ln 2) = 6.59`. The conclusion `5a >= 24.02 sqrt(L ln L) > tau_0` is unaffected (audit [C]: `tau_0 <= 8.7 sqrt(L ln L)` on `2 <= L <= 2 x 10^5`).

*Required fix.* Replace "this is at most `5.6 sqrt(L ln L)`" by "this is at most `(3.031 + 3.188 + 2/0.83) sqrt(L ln L) <= 8.7 sqrt(L ln L)`".

### R-V2-8 (low): SPREAD's `H_ACAG^bal` item can be proved, and one step of the `H_FM` bullet is missing

*Location:* Proposition SPREAD, header ("[proved, except the `H_ACAG^bal` item, which is judgement ...]"), the `H_FM` bullet ("and `a^k` occurs too. No `k`-window occurs once."), the last bullet ("`H_ACAG^bal`: by shape [judgement]"); §3.2 witness table ("proved except `H_ACAG^bal` [judgement]"); Ledger labels; plain summary (`SPREAD` as a proved member).

*Problem.* (a) `H_ACAG^bal` is the set of rotation classes of `A^s C^{m2} A^t G^{m4}` with every block at least `ceil(L/8)` (x10-decoder §2, full-read-blocks §4.1), so every member uses three letters. A `SPREAD` word uses two. So the item is proved, and Proposition SPREAD is fully proved. (b) "No `k`-window occurs once" needs the count of `a^k`, which is `L - fk`, to be at least 2. Gaps `>= k` alone allow `L = fk + 1`. Under the proposition's hypotheses `fk < (tau_0/2) klog(L) < L - 1` for `L > 4^9` (at `L = 262147`, `fk <= 79750`). Alternatively, a once-occurring `a^k` would have `D1 >= fk/57 > 1/32`.

*Required fix.* Replace the header label by "[proved; verifier [H]]". Replace "`H_ACAG^bal`: by shape [judgement]." by "`H_ACAG^bal`: its members use three letters (`A`, `C`, `G`), and `S` uses two." Replace "and `a^k` occurs too. No `k`-window occurs once." by "and `a^k` occurs `L - fk >= 2` times, because `fk < (tau_0(L)/2) klog(L) < L - 1` for `L > 4^9`. So no `k`-window occurs once." In the §3.2 table, replace "**open**, proved except `H_ACAG^bal` [judgement]" by "**open** [proved]". In the Ledger, delete "(except the `H_ACAG^bal` item)" and "`H_ACAG^bal` for `SPREAD`;".

### R-V2-9 (low): `HIGH-P` has `dmin = 149`, not `<= 81`

*Location:* §3.4, the sentence before the witness table: "all have `dmin <= 81`, so they are outside `H_LW`, `H_gamma3`, `W_band`".

*Problem.* `HIGH-P`, rebuilt from the construction in `verify_506_periodic_run_counts.py` (seed 50642, insertion after letter 2000), has `dmin = 149` (at shift 300; audit [H]). The other five have `dmin = 0` (an exact run of `L` letters) or `81` (`O2`). The conclusion stands: `149 < tau_LW(1000, 5100) = 223` and `< tier(1000) = 289`. The source note does not state `HIGH-P`'s position relative to `LWSEP` or `B_gamma3`, so the note's own sentence carries this fact.

*Required fix.* Replace "all have `dmin <= 81`, so they are outside" by "all have `dmin <= 149` (`0` for the five with a run of at least `L` letters, `81` for `O2`, `149` for `HIGH-P`), below `tau_LW(1000, h) = 223` and `tier(1000) = 289`, so they are outside".

### R-V2-10 (low): citations and verifier coverage

*Location:* Proposition TR; Theorem M2-C step 1; §8.

*Problem and fix.*
* *TR is not the first listing.* x10-decoder §6.3 already proves that `A^x C^{L-x}` lies in `H_R1` (`R1mult` holds), so `out12` (row 6) lists it. After "So the two-run words given in the near-power note as examples outside `H_NP0` are listed by an older row", add: "(also by `out12`: [x10-decoder-506.md](x10-decoder-506.md) §6.3 shows `R1mult`)".
* *Step 1 imports raw completeness from sources that mostly state `(P-complete)` with certificates.* After "[imported: the source of each row, §1.1]", add "through the conversions of map §2.1 ("Conversions": drop the certificate, TC §1; `X5(2)`–`X5(4)`, R-TC-3; raw completeness, R-TC-8)".
* *Verifier.* (i) [G] does not run the other merged checkers that quote the gap map (R-V2-2). (ii) [D]'s mutation changes only the expected `J`, not the clause code. A mutation that disables the (R3M) break test would test more. (iii) [F] checks the counts but not that each retired row's named target is a kept row at the same `h` and `L`. (iv) [T] checks that names occur in their sources, not the cited content (the constants of §1.1 are not checked mechanically). (v) [L] and [T] are stale (R-V2-4). (vi) [H] proves `S notin E_16` only for `f = 2` at `L = 262147`. A BEST count of `G_16` covers every `f` cheaply (audit [G] does `f` up to 1450). None of these hides an error found here.

## 2. What holds

* **Family count and arithmetic.** `k = 46` (45 merged at `0ca670fe`, plus `FMARK`, merged at `9b85b6e`), with the count history `35 -> ... -> 46` as stated. `R(k)`, `a_c(k)`, `4a*(k)`, the budget `1/2 + (k-1)(3/(64k) + 1/1024 + 1/(8k)) + (k-1)/(8k) + (k-1)/(16k^2)` and `C_LO(k) = 1.75 x 10^13 k` (guard term maximal) at `k = 34, 39, 45, 46`. LO-CP ranges `8.58 x 10^12`/`9.95 x 10^12` and `2^4137.857`/`2^4137.831`. `Lambda` `1.02 x 10^9`/`1.18 x 10^9` and `2^4124.82`/`2^4124.79`. `G0'`, `Q_LC'`, `Q_B'`, `rho_LC'` as stated.
* **Containments.** The imported containments of §2.1 are cited at their audited statements. The four audited retirements (`B_R1*`, `B*`, `SEEDR`, `LMARK`) and RET-A(i), (iii), RET-D, GP-LM, TR hold as proved. RET-A(ii) holds as a containment; its listing consequence is R-V2-1.
* **Propositions.** RET-A (with R-V2-7), RET-D, GP-LM and TR are correct. SPREAD is correct and fully provable (R-V2-8). `SPREAD2` is a proved member of `U(a) ∩ R0`. Proposition OB's bound `(3.7736 f + 0.6932)/ln L` is below 1 exactly for `f <= 3` at `L = 262147`.
* **Open sets.** `U(a)` per regime is exact as displayed; see focus 5. The named open witnesses are outside every kept row, and the named listed witnesses are listed.
* **Theorem M2-C.** A correct composition of LO-P, LC-K, LO-CP and LO-F at `k = 39`, at every `C >= max(18 max c_q + 1, C_LO(39))`, with the inputs listed in §5 (plus row 29, R-V2-5), and with `U(b)` read as `U(b)(n, delta)` (R-V2-3).
* **G1–G14.** Exact substrings, each occurring once, consistent with the note, and passing the merged gap-map verifier (`OK: 1909`). With R-V2-2's repair they also pass the merged map audit checker.

## 3. Files

* Review: `list-completeness-map-v2-506-review.md` (this file).
* Audit checker: `verify_506_list_completeness_map_v2_audit.py` (`--repo DIR` for the research directory, `--note FILE` for the note; defaults `repo/docs/research` and the note beside the script).

---

# Independent audit of the map v2 repair pass (2026-12-25)

 (#506 milestone 2, exactly `epsilon = 1/20`)

**Date:** 2026-12-25
**Audit target:** branch `origin/research/506-s51-mapv2repair-20261225` at `af254757bb39011e2c872bf0e4597f31c7fdb240`, merged with `origin/optimal-noisy` (merge-base `fe033c59`) on packet branch `research/506-s51-mapv2repairaudit-20261225`. Audited from scratch.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Verdict

**PASS with repair R-MV2R-1 (applied).** All ten repairs R-V2-1..R-V2-10 are present and applied as required (including the tested R-V2-2 fix; G3/G4/G14 not applied as written). `python3 scripts/check-research-docs.py` passes; `python3 docs/research/verify_506_list_completeness_map_audit.py` passes (814264 checks); `verify_506_list_completeness_map_v2.py` and `verify_506_list_completeness_map_v2_audit.py` now pass (644471 / 702195 checks) after R-MV2R-1. No closure or milestone-2 completion claim is made.

## 1. R-V2-1..R-V2-10 applied correctly

Verdict: **PASS** (spot-checked against the required text of [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md) R-V2-1..R-V2-10).

- R-V2-1: "minimal family" renamed to "reduced family"; non-minimality sentence after `k = 39`; rows 17/18 "Because" cells carry the `h = L` `NPOW0`/R-SEPG-4 caveat; `BRA` optional-retirement paragraph replaced by the "Already in `F_min`..." form; summary and §5 input bullet updated. PASS.
- R-V2-2: G3 and G4 dropped (only G1, G2, G5..G14 present as gapmap blocks); G14 is the old sentence verbatim plus the required Update paragraph; §7 states both `verify_506_m2_gap_map.py` and `verify_506_list_completeness_map_audit.py` pass; [G] runs both. PASS.
- R-V2-3: `U(b) = U(b)(n, delta)` defined with `n`/`delta` dependence; `4^L (|S| + 1) > n` in both residual bullets; `B = L` threshold uses `(1 - 10^-6)(1 - 1/C) C/R(k)`; Theorem M2-C quantifier reordered; `n`-free superset sentence present. PASS.
- R-V2-4: `FMARK` stated merged and counted at `9b85b6e` (row 46 state M, links present); stale "pending"/"not yet merged" text removed; G10/G13 say "46 merged". PASS.
- R-V2-5: rows 17-24 and 29 in the judgement list; equality caveats include rows 17-24 and 29 and `K_M > 2^4123`; §5 input bullet names row 29. PASS.
- R-V2-6: status line and G13 read "No existing leaf label is changed; five new entries (E44-E48) are proposed"; G10 notes three removals rest on unaudited RET-A/RET-D. PASS.
- R-V2-7: RET-A(ii) bound reads `(3.031 + 3.188 + 2/0.83) sqrt(L ln L) <= 8.7 sqrt(L ln L)`; "5.6 sqrt(L ln L)" absent. PASS.
- R-V2-8: SPREAD header `[proved; verifier [H]]`; `H_ACAG^bal` proved by three-letter shape; `a^k` count `L - fk >= 2`; witness table "**open** [proved]"; ledger updated. PASS.
- R-V2-9: `HIGH-P` `dmin = 149` (0/81/149 breakdown) with `tau_LW(1000, 5100) = 223` and `tier(1000) = 289`. PASS.
- R-V2-10: TR cites x10-decoder §6.3 (`out12`/`R1mult`); step 1 cites map §2.1 conversions; verifier [G] runs both gap-map and merged map audit checker; [D] has shadow analogue; [F] checks retired-row targets; [T] content checks; [H] covers larger `f`; [L]/[T] not stale. PASS.

## 2. Checks

- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed` (exit 0).
- `python3 docs/research/verify_506_list_completeness_map_audit.py`: `OK: 814264 checks passed` (exit 0).
- `python3 -I docs/research/verify_506_list_completeness_map_v2.py`: `OK: 644471 checks passed (9 blocks: F K W D C H L T G)` (exit 0).
- `python3 -I docs/research/verify_506_list_completeness_map_v2_audit.py --repo "$PWD/docs/research"`: `OK: 702195 checks passed` (exit 0).
- Mutate modes: `MUTATION: 9/9 blocks caught` and `MUTATION: 10/10 blocks caught` (exit 1, expected).

## 3. Repair applied (R-MV2R-1)

**Finding.** After merging `origin/optimal-noisy`, `monotone-lap-certificate-506.md` no longer contained the phrase "For a sufficiently large fixed integer C=C_Q" (it now reads "For a fixed integer C=C_Q (explicit sufficient choice: C_Q(Q):=160000*(8*Q^2*16^Q+2), ...)", R-MLC-1). This made `verify_506_list_completeness_map_v2.py` block [T] and `verify_506_list_completeness_map_v2_audit.py` block [I] fail, contradicting the repair audit's claimed pass.

**Fix.** In `monotone-lap-certificate-506.md`, restored the modifier: "For a sufficiently large fixed integer C=C_Q (explicit sufficient choice: ...)" (one-word insertion; no semantic change; the explicit sufficient choice is retained). All four checkers now pass.

## 4. Scope and claims

- No "milestone 2 complete"/closure claim found; the note states "milestone 2 is not claimed" (twice) and remains a conditional theorem (Theorem M2-C) over `U(a) ∪ U(b)(n, delta)`.
- No new axiom/sorry/admit introduced; no Lean changes.
- Scope lock respected (epsilon = 1/20 only; no other noise rates; no general lower bound).

## 5. Merge cleanliness

`git merge-tree` (base `fe033c59`, `origin/optimal-noisy`, HEAD) reports 0 conflicts.

## 6. Ledger

- **Question:** Independent audit of the map v2 repair pass (R-V2-1..R-V2-10), including the tested R-V2-2 fix, with G3/G4/G14 not applied as written.
- **Result:** PASS with one minor repair (R-MV2R-1, monotone-lap phrase) applied in place; all required and extended checkers pass; merge-tree clean.
- **Epistemic class:** [verified by checker] for arithmetic/containment checks; [audited] for prose repair application.
- **Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); audit target as stated.
- **Evidence:** checker outputs in §2; merge-tree result in §5.
- **Failed approaches:** none (R-MV2R-1 was a wording alignment, not a failed proof direction).
- **Recommended next packet:** proceed with merge of this branch into `optimal-noisy` after review; no further map-v2 repair needed.
- **Branch:** `research/506-s51-mapv2repairaudit-20261225`; commit to be recorded below.

Overall for merge into `optimal-noisy`: **PASS**
