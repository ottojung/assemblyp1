# Independent audit: almost-constant-proposer-506.md (marker–relay proposer `MR_0..MR_2` for almost-constant truths at `L < h < 2L`, `ONEDEF0` and Proposition CB0 at `h = L`; #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `almost-constant-proposer-506.md` (sha256 `dd10a022fec2ff22e9e1eb593bbbe26b794d4f371933da9fe92079408037f5e3`) and `verify_506_almost_constant_proposer.py` (sha256 `8813bc4c90dc22384486bff3a12811e7cb8b44b1ecf5979673ad0aedb49b2031`), intended for `docs/research/`. They were read against a read-only clone of `origin/optimal-noisy` at `ce7488c` (depth 80; the list-completeness map and its review R-LC-1..12 are merged there), the unaudited bootstrap note `near-repeat-bootstrap-506.md` and its review (R-NB-1..11), [gap-elimination-markers-506.md](gap-elimination-markers-506.md) (session-46 review), `X5` of [composition3-promise-506.md](composition3-promise-506.md) and the scope lock. The originals were copied, not edited.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular singleton-fibre truths of unknown length `h >= L >= 2`; iid uniform-start oriented reads; no `h` or `B` given; `N_A <= C N*` with `C` uniform; worst-case word-RAM `O(nL)`).
**Audit checker:** `verify_506_almost_constant_proposer_audit.py` (standard library, no shared code; own `C_506` test by enumerating every circular word with the same window multiset instead of BEST, and an own `CLOSE` written from the note's text, with a different candidate order). It prints `OK: 56888 checks passed` in about 75 s. `--mutate` is caught by all 14 blocks (`14/14`) and exits 1; it exits 3 if a block misses its mutation.
**Target verifier rerun:** `OK: 439058 checks passed` in 39 s, with every figure the note quotes (216 patterns, 31 Lemma V cases at worst ratio 0.071, need `4.852e10` at `(L, j) = (10, 0)`, work `11.26` at `u = 3`, 5172 census members, 6 outside, rounds `4888/249/29`, 3791 `f = 2` members, HOM separated at `(4, 1, 0)`, sims 8/8 and 2/2, random 95/95 with the dense family used 8 times, `1.95e8`, 11 links). `--mutate` prints `11/11` and exits 1.

## 0. Verdict

**PASS with repairs R-AC-1..R-AC-11.** Theorem MR holds as an algorithm-and-proof statement on its class `H_MR(L)`:

* the four good events and their failure budget;
* the sub-band count-one test, which is scale-free and holds at every `L`;
* the exactness of every count on the good events;
* the read constant `c_MR = 5 x 10^10`;
* the worst-case `O(nL)` work;
* Proposition H (`H_MR ⊆ C_506`);
* the LIN step's certification.

Propositions C1 and HOM-resolution and D1-0 are correct. C2 is correct for primitive words. The census figures reproduce exactly with independent code.

No finding is major. Three are moderate:

* The four new branches push the map's family past `k = 128`, so the note's family-size and fast-contest statements are outside Proposition LC-K (R-AC-1).
* Proposition CB0's conclusion, and the claim that a count at precision `1/h` needs order `L^2` reads, are contradicted by the note's own Lemma V (R-AC-2).
* The class covers far less of the bootstrap note's near-constant kind than §7 suggests. In particular the four-defect misses are not small-`L` effects: they occur at every `L = 13..24` checked (R-AC-3).

The other eight are low. They cover a work constant, a missing hypothesis, a miscount, the dense random census, quantifier gaps, inherited labels, specification gaps and verifier coverage. No leaf label changes, and milestone 2 is not claimed.

## 1. Answers to the focus questions

1. **Deterministic `O(L^4)` against `nL`.** [proved, audit [W]] For every `L >= 2` and `u >= 3`, `N_j(L, u) >= g_C m_C >= 5.0 x 10^5 L^3` (minimum `5.499 x 10^5 L^3`, over `L <= 20000` at `j = 0`, `u = 3`; it tends to `2.75 x 10^6 L^3`). Each relay round checks at most `h^3 + h^2` landings per unknown position, because a two-point candidate shape has at most `h` occurrences and the occurrences of all shapes number at most `h^2`. With `h < 2L` and `J = 4`, the deterministic work is at most `K L^4 + O(L^3)` for an absolute `K` (a direct count gives `K <= 70`). LIN adds `O(L^3)`. Under the guard this is at most `(K/(5 x 10^5)) nL <= 1.4 x 10^-4 nL`. It is `O(nL)`, which is all that (B3) needs, but it is not `o(nL)` at the minimal budget `n = N_j`. The note's `6.8 x 10^4 L^3` is a valid but weaker lower bound.
2. **Are the evaluation counts worst-case?** Yes, in form. Every per-read count is a data-independent cap: `2 K_A` in Stage A; `ceil(|F|/2^i)` arms of at most 6 points in elimination round `i`; at most `6L` in certification for any `Q_1`, since `q <= L` and `r <= 6`; at most `3H` queries of at most 7 points per `E`-block, and `H` triples per `T`-block, whatever the data. But the constant `11.3` is computed at `u = 3` only, and it is exceeded at `u = 4` (R-AC-4).
3. **Independence.** Correct. Stage A's single block is reused by Stages B and D, but only through one event `(G_A)`, which is a union bound over all `K_A` arms fixed in advance. The elimination rounds, the `g_C` certification groups, and the `J + 1` `E`-blocks and `J` `T`-blocks are fresh, and each query set is fixed by earlier blocks before its block is drawn. The `E`/`T` union bound spends exactly `2^-u-4`: `(J+1)/(2J+1) + J/(2J+1) = 1`.
4. **LIN.** Correct. Full column rank modulo `p` implies a nonzero maximal minor over `Z`, hence full column rank over `Q`. So the system has at most one rational solution. The exact integer check then certifies the 0/1 vector found modulo `p` as that solution, and the truth satisfies the system (choice of `G`; forcing is valid for 0/1 unknowns with nonnegative coefficients, including the coefficient-2 entries of `(g, b, b)` rows). Rank loss modulo `p` without rank loss over `Q` would only shrink the class. It cannot cause a wrong output.
5. **Is `H_MR` a property of `S` alone?** Yes. (H2) is stated through the deterministic exact procedure. The random run enters only through the good events, and the "every marker of `F`" clause covers Lemma E's data-dependent choice. Two tie-breaks must be fixed for this to be a definition: the letter order, and `Q_1` when both certifications apply (R-AC-10).
6. **C1 and C2, all `L`.** C1's proof is general. Audit [F] checks it at random `L = 20..60`, every case with no relay and a one-point anchor. C2's proof is general **for primitive words**. Audit [F] checks it exhaustively at `L = 13..24` (all three defect letters to `L = 16`) and at `L = 11, 12, 20`. Without primitivity C2 is false (R-AC-5).
7. **The census, exactly.** Independent code reproduces every number:
   * 5172 members and 5166 in the class;
   * no non-member in the class;
   * every `f <= 3` member in the class;
   * the same six `f = 4` words;
   * relay rounds `{0: 4888, 1: 249, 2: 29}`.

   The six are three mirror pairs, each with defect set `{0, d, 2d, 4d}` up to rotation and reflection (audit [E]). Extended by the audit [numerical]: no `f = 3` member outside `H_MR` for one defect letter at `L = 13..22` (19 030 primitive words), or for two defect letters at `L = 9..13` (16 456 primitive words with a plurality letter). This extension is an exploration run (`scratch/f3.py`, `scratch/f3b.py`, using the audit checker's functions), not a block of the checker.
8. **Coverage of the open near-constant kind.** Small, and smaller than §7 says (R-AC-3). Proved: C1 and primitive `f = 2`. The new proved part is only at `4L/3 <= h < 2L`, because gap-elimination markers already list every primitive `f <= 3` word below `4L/3`. Numerical: `f = 3`. Known misses: `f = 4` members of shape `{0, d, 2d, 4d}` at every `L` from 10 to 24 and at `L = 7, 8`, none at `L = 6, 9` (audit [H] for `L = 13..24`: 98 triples `(L, h, d)` out of 5488 members tested at `L = 13..24`, all with `h >= 4L/3`), and dense words. The bootstrap note's kind allows up to `8 tau_N` defects. Nothing beyond `f = 2` is proved.
9. **The verifier.** It runs and reproduces the note's figures, and `--mutate` reports 11/11. But the work check tests `<= 12` at `u = 3`, not the stated `11.3` for all `u`. The random census passes with two failures. Two mutations are vacuous, and four only invert a check (R-AC-11).

## 2. Findings

### R-AC-1 (moderate): the four new branches take the family past `k = 128`

*Location:* §7 refinement 5 ("LC-K (map §1.1) allows any absolute `k <= 128`. With the bootstrap note's two branches and the map's, the count stays far below that"); §7 refinement 6; Status line ("the unaudited list-completeness-map").

*Problem.* The merged map (at `ce7488c`, after R-LC-1) counts its family as `k = 30 + 5 Q7`, and fixes `Q7 = 19`, "the largest schedule with `k <= 128`", so `k = 125` (map §3.6). This note adds `MR_0`, `MR_1`, `MR_2` and `ONEDEF0`, giving 129. The bootstrap note's `TWIN` and `TWIN0` give 131 (audit [K]). Proposition LC-K, and with it Theorem LO-F, LO-CP and LIST-END, is proved only for `k <= 128`. So "far below" is false, and refinement 6 rests on LO-CP at a family size where it is unproved.

*Required fix.*

1. Replace refinement 5 by: "5. **Family size.** This note adds four branches (`MR_0`, `MR_1`, `MR_2`, `ONEDEF0`). The merged map's family has `k = 30 + 5 Q7 = 125` at `Q7 = 19`, the largest `R3` schedule with `k <= 128` (map §3.6). With the four new branches it would have 129, and 131 with the bootstrap note's `TWIN` and `TWIN0`, outside Proposition LC-K. Lowering the `R3` schedule to `Q7 = 18` gives `k = 120 + 6 = 126 <= 128` [proved, by the map's count]. The truths that need `Q = 19` then move to the `R3` open row. The alternative is to re-derive Proposition LC-K for `k <= 136` [open]."
2. In refinement 6, after "(map, Proposition LO-CP) [proved, imported]", insert "at a family size `k <= 128`, that is, after the schedule change of item 5".
3. In the Status line, replace "the unaudited [list-completeness-map-506.md](list-completeness-map-506.md) (the map)" by "[list-completeness-map-506.md](list-completeness-map-506.md) (the map; audited, merged at `ce7488c`)".

### R-AC-2 (moderate): Proposition CB0's conclusion is contradicted by Lemma V

*Location:* §6 Proposition CB0, closing paragraph ("So no fixed-constant version of the marker route is raw-complete at `h = L`. … every pattern count at precision `1/h` needs order `L^2` reads"); plain-words summary, "What stays open", third bullet ("counting patterns needs about `L^2` reads"); Ledger, Result 7; §7 refinement 7; Epistemic class (CB0 under [proved]).

*Problem.* The three bullets of CB0 are correct arithmetic: `m_A >= 437 L^2 (u + ln L)` and both thresholds, checked by audit [J]. They concern Stage A of §3, which reads one placement per read for `16L - 12` arms under a union bound. The conclusion drawn from them is wider, and it is false as stated. The note's own Lemma V(b) shows that averaging a pattern over its placements in a read divides the variance by about `L`. At `h = L`, for `S = a^{L-1} c`, the statistic `Z = (1/L) sum_j M(c, Y_j)` has `E Z = 1/L` exactly and `Var Z = ((rho - 1) + (L - 1) 59/3136)/L^2 <= rho/L` (audit [J], exact at `L = 3..6`). Bernstein then gives precision `1/(3L)` with failure `2^-u/(4L)` from at most `66 L (u + ln L)` reads. That is within `c N*` by `X5(3)` once `c >= 6.6 x 10^9`. So the count of a fixed pattern at precision `1/h` does **not** need order `L^2` reads. What fails at `h = L` is the one-placement design, together with the cost of averaging all `Theta(L)` pair arms, which is order `L^2` work per read. Nothing here excludes a count route at `h = L`.

*Required fix.*

1. Replace the paragraph "So no fixed-constant version of the marker route is raw-complete at `h = L`. The yardstick there is truly `Theta(L log L)` reads, about `log L` per rotation, and every pattern count at precision `1/h` needs order `L^2` reads." by: "So the one-placement Stage A of §3 cannot be paid at `h = L` with a fixed constant [proved arithmetic]. This is not an obstruction to counting patterns at `h = L`. Averaging a pattern over its `L - span` placements in a read divides its variance by about `L` (Lemma V): for `a^{L-1} c`, `Z = (1/L) sum_j M(c, Y_j)` has mean `1/L` and variance at most `rho/L`, so `O(L(u + ln L))` reads give its count exactly. The obstacle is work: averaging all `Theta(L)` pair arms over their placements costs order `L^2` per read. Whether a count route with `O(1)` placement-averaged patterns per read works at `h = L` is open [judgement]."
2. Plain-words summary, "What stays open", third bullet: replace "There, only `O(L log L)` reads are guaranteed, and counting patterns needs about `L^2` reads." by "There, only `O(L log L)` reads are guaranteed. That pays for counting a few patterns averaged over their positions in each read, but not for the one-position-per-read counts of all pairs used here."
3. Ledger, Result 7: replace "The count route cannot work with a fixed constant (Proposition CB0)." by "The one-placement count route of §3 cannot be paid with a fixed constant (Proposition CB0); a placement-averaged route is not excluded."
4. §7 refinement 7: replace "Proposition CB0 records why the band method does not transfer [proved arithmetic]." by "Proposition CB0 records why the band method's one-placement Stage A does not transfer [proved arithmetic]; placement averaging is not excluded [judgement]."

### R-AC-3 (moderate): the class covers little of the open near-constant kind, and the four-defect misses persist at every `L` checked

*Location:* §7 refinement 1 ("now open only outside `H_MR(L)` [proved, Theorem MR]" and its list); plain-words summary, "What stays open", first bullet; §5 census, last bullet; Ledger, Result 4; Recommended next packet (a).

*Problem.*

* **What is proved.** C1 (some non-majority letter occurs once) and C2 (primitive two-defect words). Everything else is numerical. Below `4L/3`, the merged gap-elimination row already lists every primitive word with at most three defects (its §1: the all-defect pattern spans at most `2h/3 < s_max`). So the new proved coverage is C1 and C2 at `4L/3 <= h < 2L`.
* **Three defects.** The audit's extension finds no member outside `H_MR`: one defect letter at `L = 13..22`, and two at `L = 9..13` [numerical]. This supports a general `f = 3` statement but does not prove one.
* **Four defects.** The misses are not a small-`L` effect. Every census miss has defect set `{0, d, 2d, 4d}` up to rotation and mirror. Audit [H] finds members of this shape outside `H_MR` at **every** `L = 13..24`, at one to four lengths `h` per `L`, all with `h >= 4L/3`: 98 triples `(L, h, d)` out of 5488 members tested. Both failure modes occur. Some words take a two-point anchor and then fail after one relay round (e.g. `L = 24`, `h = 47`, `d = 7`). Others have no two-point anchor and some marker of `F` fails closure (e.g. `L = 24`, `h = 42`, `d = 6`). So `H_MR` very likely misses four-defect members at every `L`.
* **The bootstrap note's kind.** It allows up to `4 kappa = 8 tau_N` defects (`>= 1160` at `L >= 400`, and vacuous where `8 tau_N >= h`, R-NB-2). Of that range, only `f <= 2` and the singleton-letter words are proved to be in the class.
* **The label.** "[proved, Theorem MR]" on "open only outside `H_MR(L)`" is a tautology. It says nothing about how much is covered.

*Required fix.*

1. Replace refinement 1 by: "1. **`R1` and `R2` with `h < 2L`, near-constant part.** [proved] `MR` lists every truth of `H_MR(L)`. In particular (C1, C2) it lists every in-band truth with a non-majority letter that occurs once, and every primitive two-defect truth. Below `4L/3`, all primitive truths with at most three defects were already listed by gap-elimination markers, so the new proved coverage is C1 and C2 at `4L/3 <= h < 2L`. [numerical] Every member with three defects is in `H_MR` in the census and in the audit's extension (one defect letter to `L = 22`, two to `L = 13`). Known remainder:
   * members with four defects at `{0, d, 2d, 4d}`, and their mirrors, outside `H_MR` at every `L` from 10 to 24 and at `L = 7, 8` (audit [H] and its exploration), all with `h >= 4L/3`;
   * dense words for which some marker of `F` fails closure (§5);
   * possibly words with no marker in `F`.

   Most of the bootstrap note's near-constant kind (up to `8 tau_N` defects) therefore stays open."
2. Plain-words summary, "What stays open", first bullet: replace "The smallest seen have length 13 at read length 7;" by "The smallest seen have length 13 at read length 7, and the same shape (defects at `0, d, 2d, 4d`) gives such genomes at every read length checked, up to 24;".
3. Ledger, Result 4: append "; the same `{0, d, 2d, 4d}` shape misses at every `L = 13..24` (audit)".
4. Recommended next packet (a): replace "Characterise the 4-defect mirror families." by "Characterise the 4-defect mirror families, starting with `{0, d, 2d, 4d}`, which misses at every `L` checked."

### R-AC-4 (low): the work constant `11.3` fails at `u = 4`

*Location:* §4, Work (B3) ("The total is at most `11.3 N_j L`"; "`N_j >= g_C m_C >= 6.8 x 10^4 L^3`, so under the guard `O(L^4) <= O(nL)`"); §8 [D].

*Problem.* The ratio is computed at `u = 3` only. The elimination work carries `sum_i (u + i + 8)/2^i <= 2u + 18`, against the certification's `g_C = ceil((u+4)/2)`. That quotient is largest at `u = 4`, where it is 6.5 against 6 at `u = 3`. Audit [W] (exhaustive `L <= 20000` at `u = 3..8`, a grid to `10^15` at `u <= 200`) gives:

* `11.580` at `L = 10^6`, `u = 4`;
* `11.703` at `L = 143`, `u = 4`, the largest found;
* `6 + 0.8661 x 6.5 = 11.634` as the leading term as `L -> infinity`.

All stay below 12. The `O(L^4)` deterministic term has no constant.

*Required fix.*

1. Replace "The total is at most `11.3 N_j L`." by "The total is at most `12 N_j L` for every `L >= 2` and `u >= 3` [numerical: largest found `11.703`, at `L = 143`, `u = 4`; exhaustive for `L <= 20000`, `u = 3..8`, a grid to `10^15` for `u <= 200`, and the leading term `6 + 0.8661 max_u (2u + 18)/ceil((u+4)/2) = 11.634` as `L -> infinity`]."
2. Replace "`N_j >= g_C m_C >= 6.8 x 10^4 L^3`, so under the guard `O(L^4) <= O(nL)`." by "Each relay round makes at most `h^3 + h^2` landing checks per unknown position, so the deterministic parts cost at most `K L^4 + O(L^3)` word operations for an absolute `K` (a direct count gives `K <= 70`). Under the guard, `n >= N_j >= g_C m_C >= 5 x 10^5 L^3` for every `L >= 2`, so they cost at most `1.4 x 10^-4 nL`. This is `O(nL)`, not `o(nL)`, at the minimal budget."
3. In §8 [D], replace "work at most `11.3 nL`" by "work at most `12 nL`, for `u = 3..80`".

### R-AC-5 (low): Proposition C2 needs primitivity

*Location:* §5 Proposition C2 (statement); plain-words summary ("every genome with exactly two defects"); §7 table row ("every `f = 2` word (C2)"); Ledger, Result 3 ("every two-defect word").

*Problem.* `S = aabaab` (`L = 4`, `h = 6`) has `f = 2`, a majority letter and `L < h < 2L`. But it is a square, so it has no marker, and it is in neither `H_MR` nor `C_506` (audit [F]). The proof uses primitivity ("`delta != h/2` because `S` is primitive"), but the statement does not assume it.

*Required fix.* Replace "Every `S` with `f = 2`, `5 <= |S|`, and `L < |S| < 2L` is in `H_MR(L)`." by "Every primitive `S` with `f = 2`, `5 <= |S|` and `L < |S| < 2L` is in `H_MR(L)`." In the plain-words summary, the table row and Ledger Result 3, replace "every genome with exactly two defects", "every `f = 2` word" and "every two-defect word" by "every primitive genome with exactly two defects", "every primitive `f = 2` word" and "every primitive two-defect word".

### R-AC-6 (low): the letter-certified case is miscounted

*Location:* §5, proof of Proposition C2 ("binary `L = 20`, `h = 39`, `delta = 19 > 18 = s_max`; seven such words, verifier [F]").

*Problem.* At `L = 20` with one defect letter there is exactly one such word (`delta = 19`, `h = 39`). The verifier's 7 is a total over its whole loop: three at `L = 11` (`h = 21`, `delta = 10`, three letters), three at `L = 12` (`h = 23`, `delta = 11`) and one at `L = 20` (audit [F]).

*Required fix.* Replace "The letter case does occur: binary `L = 20`, `h = 39`, `delta = 19 > 18 = s_max`; seven such words, verifier [F]." by "The letter case does occur. It gives one binary word at `L = 20`, `h = 39`, `delta = 19 > 18 = s_max`, and, with three possible defect letters, three words each at `L = 11`, `h = 21`, `delta = 10` and at `L = 12`, `h = 23`, `delta = 11`: seven in all, verifier [F]."

### R-AC-7 (low): "all 95 random members in `H_MR`" is not established for the dense words

*Location:* §5 Random census ("All 95 members drawn were in `H_MR`"); plain-words summary ("All 95 random tests … are in the class"); Ledger, Result 4 ("every random member tested at `L = 40, 100`"); §8 [I].

*Problem.* For the 8 dense words (`f = 40, 60`), (H2) requires closure from **every** marker of `F`. Only 4 sampled markers per word were tried, as the note itself says two sentences later. A dense word drawn the same way (`L = 100`, `h = 102`, `f = 40`) has 2894 markers in `F` (audit [M]). The verifier's [I] also passes with up to two failures (`okn >= tot - 2`).

*Required fix.* Replace "All 95 members drawn were in `H_MR`:" by "All 87 sparse members drawn are in `H_MR`. For the 8 dense members, closure succeeded from 4 sampled markers of `F` each. A dense word has thousands of markers in `F` (audit [M] counts 2894 for one), so their membership is not established:". In the plain-words summary, replace "All 95 random tests at read lengths 40 and 100, sparse and dense, are in the class." by "All 87 sparse random tests at read lengths 40 and 100 are in the class; the 8 dense ones closed from every marker sampled (4 each)." In Ledger Result 4, replace "every random member tested" by "every sparse random member tested". In the verifier, require `okn == tot`.

### R-AC-8 (low): two quantifiers rest on samples where one-line proofs exist

*Location:* §4 Read budget ("On sample `L` up to `10^9`, `u = 3..80` never does worse than `u = 3`"); Proposition D1-0 proof ("for every `L >= 3` and `u >= 3` on the verifier's grid").

*Problem.* For `L <= 20000` and `u > 3`, the read constant is checked only at seven values of `L`. `ONEDEF0`'s constant is checked only on a grid. Both are true for every `L` and `u`, and audit [D] and [I] check both.

*Required fix.*

1. Replace "On sample `L` up to `10^9`, `u = 3..80` never does worse than `u = 3`." by "For `u > 3` no term, divided by `u`, exceeds its value at `u = 3`. The blocks `m_A`, `m_E` and `m_T` have the form `ceil(alpha u + gamma)` with `gamma >= 3`, and `ceil(alpha u + gamma)/u <= alpha + (gamma + 1)/u <= alpha + gamma/3` for `u >= 4`. The elimination blocks are multiples of `u + i + 8`. And `ceil((u+4)/2)/u <= 4/3`, with equality only at `u = 3` [proved; audit [D] checks it term by term]."
2. In Proposition D1-0, replace "for every `L >= 3` and `u >= 3` on the verifier's grid (largest ratio `1.952 x 10^8`) [verifier [J]]" by "for every `L >= 3` and `u >= 3`: `m0 <= k0 L(u + 3) + 1` with `k0 = 2(19/400 + 14/90)(15/7)^2 ln 2 < 1.292`, and `(u + 3)/(u + ln L) <= 6/(3 + ln 3)`, so `m0/(10^-8 L(u + ln L)) <= 1.974 x 10^8` (audit [I]). The grid maximum is `1.952 x 10^8` [verifier [J]]".

### R-AC-9 (low): pair-statistics and single-read statements carry [proved] beyond what is proved

*Location:* §2, first bullet ("[proved] **Single reads.** … That covers every truth with `2f < log_15(#reads)`"); Failed approaches ("*Pair statistics alone.* Proposition HOM, and mirror images in general (proved)"); Ledger, Result 5 ("pair counts cannot split mirror images (proved)"); plain-words summary, point 2.

*Problem.* Two things are proved. Lemma A holds. Mirror images with one defect letter have identical exact pair counts (audit [L]), so no rule that is a function of exact pair counts, such as LIN, can split them. That *empirical* pair counts cannot split them is the bootstrap review's R-NB-3, a judgement. The consequence drawn in §2, that "some window pair cannot be told apart by any single read, with the needed reliability", quantifies no reliability and is not a theorem.

*Required fix.*

1. In §2, first bullet, replace the label "[proved]" by "[proved: Lemma A; its consequence for placement is judgement]".
2. Replace the Failed-approaches item by "*Pair statistics alone.* Proposition HOM, and mirror images in general. Their exact pair counts agree (proved), so no rule that is a function of exact pair counts, such as LIN, can split them. That empirical pair counts cannot is [judgement] (bootstrap review R-NB-3)."
3. Replace Ledger Result 5's first sentence by "Homometry: the exact pair counts of mirror images agree (proved), so LIN cannot split them."

### R-AC-10 (low): the exact procedure leaves tie-breaks and one exit undefined

*Location:* §0 "Majority letter" against (H1) "strict majority letter"; §3 Stage B ("then the letters"; the choice of `Q_1`; "let `Q_1` be the arm it returns").

*Problem.* `H_MR` is defined through the exact procedure, so its tie-breaks are part of the definition.

* §0 defines a plurality letter (strictly largest count). (H1) says "strict majority", and the algorithm and both checkers use plurality. For example, `a^5 b^3 c^3` has a plurality but no majority.
* The letter order is not fixed.
* When `SMALL` is nonempty and `span(Q_0) <= s_max`, both certifications apply. The checkers take marker certification.
* Lemma E can return no arm. That is outside its good event, but the algorithm needs an output there for (B3).

The candidate order in Stage F(iii) does not matter: any usable relay reveals the same letter, and the audit's `CLOSE` uses a different order and reproduces the census.

*Required fix.*

1. In (H1), replace "`S` has a strict majority letter `a`" by "`S` has a letter `a` of strictly largest count (§0)". Make the same change in Propositions C1 and H.
2. In Stage B, replace "then the letters." by "then the letters, in the order `A < C < G < T`."
3. After "(*letter certification* with `b* = min SMALL`)", add: "If both apply, use marker certification."
4. Replace "let `Q_1` be the arm it returns (marker certification)" by "let `Q_1` be the arm it returns (marker certification); if it returns none, output `A^L`".

### R-AC-11 (low): verifier coverage

*Location:* `verify_506_almost_constant_proposer.py`; §8.

*Problem.*

* [D] checks the work ratio as `<= 12`, at `u = 3` only. The note states `11.3` (R-AC-4).
* [I] passes with two failures, while the note states 95/95 (R-AC-7).
* Two mutations are vacuous: [H] sets its target to `runs + 1`, and [K] looks for a file that does not exist.
* Four mutations only invert a check rather than perturb a claim: [F] `nletter == 0`, [G] `same`, [I] `usedF == 0`, [J] `rat < 10^10`.
* `--mutate` exits 1 whatever it catches.
* Three docstrings misstate the coverage: [C] says `L = 2..400` but runs `2..119` and four more; [E] says `f <= 4` at `L = 6..12` but uses `f <= 3` at `L = 11, 12`; [F] says `L = 4..20` but runs `4..12` and `20`.
* [K] resolves links in `../w12` and `../w13`, outside the repository. At `ce7488c` the map is merged, so only the bootstrap note still needs a sibling folder.

*Required fix.*

1. Make [D] check `work <= 12` for `u = 3..80` and add the leading-term bound.
2. Make [I] require `okn == tot`, and report the dense words separately.
3. Replace the vacuous mutations by perturbations of a claim (for example `11.3` in place of `12`, or the six census words replaced by five).
4. Exit 3 when a block misses its mutation.
5. Correct the three docstrings.
6. Drop the `w12` fallback in [K].

## 3. What holds

* **Lemma S** (exact): `sum_y K(y|x) M(w, y) = [w = x]`, second moments `3307/3136` and `59/3136`, `|X_Q| <= (59/56)^r`, and `E X_Q = c(Q)/h` on 144 random patterns (audit [A]).
* **Lemma V** (a) and (b) by exact enumeration at `L = 5` (12 cases, worst ratio 0.054; audit [B]). The variance argument (overlap count `r^2 - r + 1`, Cauchy–Schwarz, conditional mean in `{0, 1/q}`) is correct.
* **Lemma E** as re-derived. It matches the reviewed §2 of gap-elimination markers, and its exponent arithmetic is correct.
* **The sub-band tests** (audit [C]). In units of `1/H_j`, with `t = h/H_j in (1, 4/3]`, every inequality is monotone in `t`, so the `t = 4/3` and `t -> 1` checks prove it for every `L`. These are the count-one test, the majority gap, `h eps_j <= 1/12`, ratio rounding (`f_b <= 4` exact, `f_b >= 5` above `4.5`, checked to `f_b = 59`) and `delta_j(2h^2 + h) < 1`. A brute-force pass over every `h`, `L = 2..300`, agrees. The three sub-bands cover `(L, 2L)`.
* **Certification and voting**: Chebyshev at `1/64`, and the majority vote `2^{g_C} 8^{-g_C} <= 2^-u-4`.
* **The read constant** `c_MR = 5 x 10^10`. Recomputed with independent block formulas, need `4.8525 x 10^10` at `(L, j) = (10, 0)` with the note's rational log bounds. That is `+1.7 x 10^6` over the `math.log` value, so the substitution is harmless. Exhaustive to `L = 20000`, and an independent decreasing majorant gives `4.8119 x 10^10` for every `L > 20000` and `u >= 3` (audit [D]).
* **(B3)**: worst-case `O(nL)`, with the guard and sub-band check unconditional and every loop bounded by `L`, `H` or `|F|` (constants as in R-AC-4).
* **Independence and union bounds** (focus 3), and **LIN's certification** (focus 4).
* **Proposition H**, including the primitivity step and the "every marker" clause: no non-member is in the class in the census (audit [E]).
* **Proposition C1** at every `L`, and **C2** for primitive words at every `L` (audit [F]).
* **The census of §5**, every number, with independent membership and closure code (audit [E]).
* **Proposition HOM's pair**: equal pair spectra, both in `C_506(30)` and `H_MR(30)` with anchor `(C at 0, C at 1)`, separated by the anchored count `(0, 1, 4)`, 1 against 0 (audit [G]).
* **The mirror-homometry identity** for one defect letter (audit [L]).
* **Proposition D1-0**: the means `(L - 2) lambda` and `lambda`, the Bernoulli variance `19/400`, the Bernstein budget `8 x 2^-u-3 = 2^-u`, and the constant `10^9` for every `L >= 3`, `u >= 3` (closed form `1.974 x 10^8`; audit [I]).
* **Proposition CB0's three arithmetic bullets** (audit [J]).

## 4. Memory and process notes

* The audit's census, `C2` and residual searches use exact counts (the good-event oracle), as the target does. Neither checker runs `MR_j` at its true block sizes. The target's [H] simulation runs at scaled sizes.
* The `{0, d, 2d, 4d}` search of audit [H] is limited to `L = 13..24` for run time. An exploration run (`scratch/timeH.py`) covered `L = 6..24` in 32 s: misses at `L = 7, 8, 10, 11, 12` and at every `L = 13..24`, none at `L = 6, 9`.
