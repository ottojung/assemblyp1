# Independent re-audit of the `X10'` rest repair: `Phi_16(S) = 1`, the `E_16^c` witness `W33`, and the `L = 435` `A_dag` obstruction (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4/O5)

Status: **independent re-audit; the repaired `E_16^c` claim and the new `E_16^c` witness pass, one residual over-claim is repaired (PASS with repair); the `L >= 400` slice stays OPEN. Not Lean-checked. No milestone completion, no general lower bound.** Session 50, 2026-12-14, branch `research/506-s50-x10restfixaudit-20261214`, based on `origin/research/506-s50-x10restfix-20261214` at `5e56388f` with `origin/optimal-noisy` merged in (merge commit `533182a6`). I wrote none of the audited material.

Audited: [x10-rest-fix-506.md](x10-rest-fix-506.md), the repaired [x10-rest-506.md](x10-rest-506.md), the repair record appended to [x10-rest-audit-506.md](x10-rest-audit-506.md), the O4/O5 entries of [m2-gap-map-506.md](m2-gap-map-506.md), and the four verifiers `verify_506_x10_rest.py`, `verify_506_x10_rest_fix.py`, `verify_506_x10_rest_audit.py`, `verify_506_m2_gap_map.py`.

My own exact verifier: [verify_506_x10_rest_fix_audit.py](verify_506_x10_rest_fix_audit.py) (standard library and `fractions.Fraction` only; exact integer/`Fraction` arithmetic; no randomness; no floating point in any decision or printed value; 67 recorded checks, all passing, exit 0). No code is imported, executed or copied from the branch's verifiers; the definitions are read from the merged notes and re-implemented.

Labels: **PASS** (claim verified), **PASS with repair** (claim true after a stated correction), **FAIL** (claim false as stated), **proved here**, **verified finite** (exact bounded computation, evidence for the instance only), **OPEN**.

## 0. Definitions used (from the merged notes, not from the branch's code)

At `B = L`, `h = L`: `H_10` is the set of primitive length-`L` words; for `k >= 9`, `H^(k) = {S in H_10 : the L cyclic k-windows of S are pairwise distinct}`, `k*(S) = min{k >= 9 : S in H^(k)}`; `E_k = {S in H_10 : L >= k and G_k(D_k(S)) has exactly one Eulerian circuit up to rotation}` and `Phi_k(S)` is the number of those circuits (`S in E_k` iff `Phi_k(S) = 1`); `E_k^c` is the complement in `H_10`.

From [x10-decoder-half-506.md](x10-decoder-half-506.md) Section 2 and [x10-decoder-506.md](x10-decoder-506.md) Section 2:

```
H_R1(L) = {S in H_10 : L >= 10 and R1mult(G9(D_9(S)))},
A_dag(L) = {S in H_10 primitive : some cyclic 9-mer a occurs exactly once
            and W(a) = sum_{w != a} 60^{-d(w,a)} <= 1/20 over the L cyclic
            9-windows},                                 400 <= L <= 4^9,
COVER_anchor = (H_V u H_ACAG^bal) u NP1-home,
SUPERLIN = SING u C2odd u C3neq u REFL,      SING = some letter occurs once,
RES = H_10 \ [COVER_anchor u SUPERLIN u A_dag],
A = (H_V u H_ACAG^bal) u A_dag u H_R1,
U = {k* >= 16} cap (SUPERLIN \ [NP1-home u A]),
H_SING16 = SING cap H^(16).
```

`R1mult` is the multiplicity reading: every 8-mer vertex of `G9(D_9(S))` has total non-loop out-edge multiplicity at most `1`. `H_V` needs `L >= 100` (or `L <= 9`), `H_ACAG^bal` needs `L >= 1600`, `NP1-home` needs `L >= 2000`, `A_dag` is defined for `400 <= L <= 4^9`. Hence at `L = 32, 33` one has `A = H_R1` exactly, and at `L = 435` the `A_dag` summand is live. All of this is the merged audited definition layer; I introduce no new model.

## 1. Independent computation of `Phi_16`

Three methods, all mine, none the branch's (the branch uses BEST with an integer Bareiss determinant plus a canonicalised brute force):

* **[X] excursion decomposition (combinatorial count, also a short proof).** If `G_16` has a single branch vertex `u`, every other vertex has `outdeg = indeg = 1`, and the `m` forced `u`-excursions are pairwise distinct edge sequences partitioning the edges, then every Eulerian circuit is exactly a cyclic order of the excursions, so `Phi_16 = (m-1)!`.
* **[D] fixed-edge depth-first enumeration.** Count the linear Eulerian circuits whose first edge is one fixed edge; every circuit up to rotation has exactly one such representative, so the count is `Phi_16`.
* **[B] BEST theorem** `Phi_16 = t_w prod_v (outdeg(v)-1)! / prod_e mult(e)!` with the directed Matrix-Tree determinant `t_w` of the reduced out-degree Laplacian, computed over `Fraction` by Gaussian elimination.

| word | `L` | [X] | [D] | [B] |
|---|---|---|---|---|
| `S = C A^15 D A^15` | 32 | `1` (2 excursions of 16 edges) | `1` | `1` |
| `W33 = C A^15 G A^16` | 33 | `2` (3 excursions of 16, 1, 16 edges) | `2` | `2` |
| `W435 = A^15 C B_1 A^15 G B_2 A^15 T B_3` | 435 | `2` (3 excursions) | `2` | `2` |

The three methods agree on all three words. This is a proof for the excursion count (the bijection above) and an exact finite verification for each word.

## 2. Verdicts per item

| Item | Verdict |
|---|---|
| `S` primitive, `SING` (`C=1, A=30, D=1`), `H^(16)`, `k* = 16` | **PASS** |
| `S notin H_R1` (`R1mult` fails exactly at `A^8`, non-loop multiplicity 2: `A^8 C`, `A^8 D`); at `L = 32` all other `A` summands vacuous, so `S notin A` | **PASS** |
| `S in U ∩ H_SING16` | **PASS** |
| `Phi_16(S) = 1` and `S in E_16` (the earlier `E_16^c` claim is false) | **PASS** (the earlier claim stays **FAIL** in the history) |
| Repair notice withdrawing the `E_16^c` claim; Theorem 1 restated as `S in U ∩ H_SING16 ∩ E_16` | **PASS** |
| Withdrawal of the clause "certifies the part of `U \ E_16` inside `H^(16)`" everywhere | **PASS with repair** (two residual sentences still identified `U ∩ H_SING16` with that part; repaired here, Section 3) |
| Earlier audit FAIL verdicts kept, repair record only appended | **PASS** (`git diff 15fe3196 5e56388f` on the audit file: 14 insertions, 0 deletions) |
| `W33` primitive, `SING` (`C=1, A=31, G=1`), `H^(16)`, `k* = 16`, `notin H_R1`, `notin A` | **PASS** |
| `W33 in U ∩ H_SING16` | **PASS** |
| `Phi_16(W33) = 2`, so `W33 in E_16^c` | **PASS** |
| `H_SING16 ∩ U ⊆ E_16` is false (witness `W33`) | **PASS** |
| Targeted `A`-run search, `L = 17..32`: no witness | **PASS** (independently re-run with the same necessary conditions, which are weaker than `H_SING16 ∩ U ∩ E_16^c`; `W33` is in the family at `L = 33`) |
| Three-`A^15` one-letter-block census `L = 48..51`: witness at 48, 49, none at 50, 51 | **PASS** (booleans independently reproduced) |
| `W435`: primitive, `SING`, `H^(16)`, `k* = 16`, `notin H_R1`, single branch vertex `A^15` of degree 3, `Phi_16 = 2` | **PASS** |
| Exact `W(AAAAACCCC) = 350267247782597/10077696000000000` for `W435` | **PASS** (multiplicity reading; the support-only value is also `<= 1/20`) |
| `W435 in A_dag`, hence in `A`, hence `notin U` | **PASS** |
| `U ∩ H_SING16 ∩ E_16^c` at `L >= 400` stated **OPEN** (no witness, no emptiness proof) | **PASS** (honest openness, no false closure) |
| Any merged result relying on the withdrawn claims | **PASS** (none found) |
| Gap map O4/O5 status | **PASS** (both **OPEN**, entries accurate) |
| `W33` breaking a merged claim | **PASS** (none; Section 5) |
| `verify_506_x10_rest_audit.py` exiting 1 | **PASS** (by design; no runner executes it, Section 7) |

## 3. The residual over-claim and its repair

The audit [x10-rest-audit-506.md](x10-rest-audit-506.md) refuted the clause "Since `U ∩ H_SING16` is nonempty, this certifies the part of `U \ E_16` inside `H^(16)`": the part of `U \ E_16` inside `H^(16)` is `U ∩ H_SING16 ∩ E_16^c`, not `U ∩ H_SING16`. The repair notice of [x10-rest-506.md](x10-rest-506.md) says the clause is withdrawn, and Corollary 2 and the ledger now say it correctly. But two sentences of the same note still made the wrong identification:

* Section 0 (the paragraph fixing the remainder): "whether `U ∩ H_SING16` (the part of `U \ E_16` **inside** `H^(16)` ...) is nonempty was **open**";
* Section 2 (the sentence opening the slice certificate): "the part of `U \ E_16` lying inside `H^(16)` (namely `U ∩ H_SING16`) is covered by the anchor decoder".

Both are false as written (`W33` is in `U ∩ H_SING16` but not in `U \ E_16`, and `W33` is in `H^(16)`). They contradict the note's own repair notice. I repaired them on this branch: the first now says "the part of `U` inside `H^(16)`" and adds that the part of `U \ E_16` inside `H^(16)` is `U ∩ H_SING16 ∩ E_16^c`, "which is not the same set"; the second now says only that `U ∩ H_SING16` is covered by `ANCHOR`, and that this does not cover the part of `U \ E_16` inside `H^(16)`, which is `U ∩ H_SING16 ∩ E_16^c`. The `H_SING16` certificate itself is untouched and remains the imported audited Theorem A/A'.

This is a text repair, not a change of any mathematical claim, constant or status.

## 4. Withdrawal honesty

Grepping the merged docs for the withdrawn claims:

* `x10-rest-506.md`: the top repair notice withdraws the `E_16^c` claim and the "certifies ..." clause; Lemma 1.1 item 4, Theorem 1, Section 2, Section 5, Section 6 and the ledger state `Phi_16(S) = 1`, `S in E_16`, `S in U ∩ H_SING16 ∩ E_16`. After the Section 3 repair, no sentence identifies `U ∩ H_SING16` with `U ∩ H_SING16 ∩ E_16^c`.
* `x10-rest-audit-506.md`: the FAIL verdicts are intact, and the repair record is appended without editing them (`14 insertions, 0 deletions`). The record states the `E_16^c` half of Theorem 1 stands FAIL for the audited revision `4b1d9231` and that the follow-up `W33` witness answers its Section 6.
* `x10-rest-fix-506.md`: states the repair and the new witness, and states `L >= 400` **OPEN**.
* `m2-gap-map-506.md`: the O4 entry (lines 1018-1038) and the O5 entry (lines 1129-1137) record the repair, the `L = 33` witness, the refutation of the inclusion, and the `L = 435` `A_dag` obstruction; both obligations stay **OPEN**.

Dated historical statements that are now superseded but were deliberately not edited: the audit's Section 6 sentence "whether `U ∩ H_SING16 ∩ E_16^c` is nonempty is open" (superseded by the appended repair record), and the gap-map sentences "`U cap H_SING16` is not known to be nonempty" (line 970) and "`U cap H_SING16 cap E_16^c` is still not known to be nonempty" (line 1013) in the earlier chronological entries. They are history at their dates, and later entries in the same files state the settled facts. The packet requires the earlier FAIL verdicts to be kept, so I do not edit them.

## 5. Does `W33` break a merged claim?

No. I checked the merged notes for claims that `W33` would refute:

* No merged note asserts `H_SING16 ∩ U ⊆ E_16` (grep over `docs/` and `AssemblyP1/*.lean`; the only mentions are as an open question or a refuted possibility: the audit's Section 6 and recommended next packet, the repair note's refutation, and the gap map's record of it).
* The `H_SING16` slice certificate (Theorem A `(P-complete)` and Theorem A' `(P-sound)` of [x10-anchor-506.md](x10-anchor-506.md)) is a statement about all of `H_SING16`, independent of `E_16`; `W33 in H_SING16`, so it neither breaks nor strengthens it.
* The remainder display `H_10 \ VC'' = (T_16 \ E_16) u (P \ E_16) u (U \ E_16)` puts `W33` in the `U \ E_16` piece; it claims no emptiness of any piece.
* O4/O5 ask for decoders and slice `(P-sound)`; `W33` at `L = 33 < 400` is covered by `SHORT` and changes no `L >= 400` status.
* [x10-anchor-506.md](x10-anchor-506.md) Section 5 says "the `SING` part of `U \ E_16` is open". That is a statement that no decoder is known, not that the set is empty; `W33` shows the set is nonempty, and the decoding question remains open.

The only statements that `W33` makes false are the two residual sentences repaired in Section 3 (and the dated historical "open" sentences of Section 4, which the packet requires to be preserved). If a future branch asserts `H_SING16 ∩ U ⊆ E_16`, it will be refuted by `W33`.

## 6. The `L = 435` `A_dag` computation

I regenerate the lexicographically least binary de Bruijn cycle of order 9 over `{C,G}` with my own FKM implementation and build the exact word used by the branch's verifier instance: three arcs of 128 letters starting at offsets `0, 150, 300`, each followed by a marker `C, G, T`, prefixed by `A^15` and with one `D` inserted at position 50 of the second block; `L = 435`. (The note's recipe is underdetermined - any de Bruijn cycle and any three disjoint arcs would do - so the exact fraction is a claim about this instance; I check that instance's word.) I then recompute `W` directly from the cyclic 9-windows as a `Fraction`:

* the 9-mer `AAAAACCCC` occurs exactly once;
* the exact sum with multiplicities (literally over the `L` windows, the merged definition's reading) is `350267247782597/10077696000000000`, which equals the claimed value, and `20 * 350267247782597 = 7005344955651940 <= 10077696000000000`, so it is `<= 1/20`;
* the support-only sum (each distinct 9-mer once) is `350251682606597/10077696000000000 <= 1/20` as well, so `A_dag` membership is not sensitive to the reading; the exact displayed value is the multiplicity reading.

`W435` is primitive, has `H^(16)` and `k* = 16`, is not in `H_R1`, has the single branch vertex `A^15` with degree 3, and `Phi_16(W435) = 2`. Since `A_dag` is a summand of `A`, `W435 in A` and hence `W435 notin U`. This is an exact negative instance for one structured family, not a proof that `U ∩ H_SING16 ∩ E_16^c` is empty at `L >= 400`; that remains **OPEN**.

## 7. The verifier that exits 1 by design

`verify_506_x10_rest_audit.py` records one deliberate FAIL, the audited note's `Phi_16 >= 2` claim, and ends with `sys.exit(1 if nfail > 0 else 0)`. Meant to be run as `python3 docs/research/verify_506_x10_rest_audit.py`: expected exit code **1**, with `FAILURES: 1` and the single FAIL line `[W] NOTE'S CLAIM Phi_16 >= 2 (used to prove S notin E_16): FAILS, Phi_16 = 1`. A scripted runner should assert exactly that (exit 1 and one expected FAIL), not exit 0.

No runner in the repository executes it: `scripts/check-research-docs.py` checks required files and markdown links only, and none of the four GitHub workflows (`.github/workflows/{ci,documents,pages,signed-commits}.yml`) runs `docs/research/verify_*.py`. So no doc check or CI-style runner treats its exit 1 as a failure. My own verifier `verify_506_x10_rest_fix_audit.py` exits 0.

## 8. Honesty: proved, checked, open

* **Proved here:** the excursion count `Phi_16 = (m-1)!` for a single branch vertex with forced distinct excursions; `Phi_16(S) = 1`; `Phi_16(W33) = 2`; `W33 in U ∩ H_SING16 ∩ E_16^c` (the memberships are direct exact checks from the definitions, and `A` is `H_R1` at `L = 33` by the stated scopes).
* **Verified finite:** all the exact counts and memberships in the verifier (67 checks), including the `L = 435` fraction, the `L = 17..32` search and the `L = 48..51` census.
* **Open:** `U ∩ H_SING16 ∩ E_16^c` at `L >= 400`; `P \ E_16`; `T_16 \ E_16`; full `(P-sound)` for `B > L`. I claim none of these.
* **Not claimed:** any decoder, any general lower bound, any milestone completion.

## Ledger

- **Question.** Is the #506 milestone-2 repair on `research/506-s50-x10restfix-20261214` correct and honestly withdrawn where it was refuted - in particular `Phi_16(S) = 1` (`S in E_16`), the `E_16^c` witness `W33` in `U ∩ H_SING16`, the exact `L = 435` `A_dag` computation, the gap-map O4/O5 status - and does `W33` break any merged claim?
- **Result.** All the substantive claims pass under my own exact code: `Phi_16(S) = 1` and `Phi_16(W33) = 2` (excursion count, fixed-edge DFS and BEST/Fraction determinant agree), `W33 in U ∩ H_SING16 ∩ E_16^c`, so `H_SING16 ∩ U ⊆ E_16` is false; the `A`-run search has no witness at `L = 17..32`, the three-`A^15` census matches at `L = 48..51`; `W435` lies in `A_dag` with the exact claimed `W` and is not in `U`; `L >= 400` remains open. One residual over-claim was found and repaired: two sentences of `x10-rest-506.md` still identified `U ∩ H_SING16` with the part of `U \ E_16` inside `H^(16)`. Earlier FAIL verdicts are preserved, no merged result relies on the withdrawn claims, and no merged claim is broken by `W33`.
- **Epistemic class.** Independent audit note: exact finite verification plus short combinatorial proofs; the `W33` memberships are direct checks against imported audited definitions. Not Lean-checked.
- **Assumptions.** Exactly `eps = 1/20`; the scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the `h = L` (`B = L`) slice; the merged definitions of [x10-decoder-half-506.md](x10-decoder-half-506.md), [x10-decoder-506.md](x10-decoder-506.md), [x10-t16-506.md](x10-t16-506.md), [x10-remainder-506.md](x10-remainder-506.md) and [x10-anchor-506.md](x10-anchor-506.md).
- **Evidence.** [verify_506_x10_rest_fix_audit.py](verify_506_x10_rest_fix_audit.py) (67 exact checks, all passing, exit 0); the branch verifiers run and checked for output and exit codes: `verify_506_x10_rest.py` (41 checks, exit 0), `verify_506_x10_rest_fix.py` (64 checks, exit 0), `verify_506_x10_rest_audit.py` (47 checks, one deliberate FAIL, exit 1), `verify_506_m2_gap_map.py` (641 checks, exit 0); `scripts/check-research-docs.py` passes.
- **Failed approaches.** None new; the on-record ruled-out routes are the ones the repair lists (non-cyclically-equal excursions do not give `Phi_16 >= 2`; Lemma 2.2 does not prove the inclusion; `A`-rich scaled families land in `A_dag`).
- **Recommended next packet.** (a) `U ∩ H_SING16 ∩ E_16^c` at `L >= 400`: a structured family outside `A_dag`, or a proof that `H_SING16 ∩ U ⊆ A_dag` there. (b) `P \ E_16` slice `(P-sound)` (NP1-home folding soundness). (c) `T_16 \ E_16` with a statistic outside the C1/C2/CL families.
- **Branch and commit.** `research/506-s50-x10restfixaudit-20261214`, based on `origin/research/506-s50-x10restfix-20261214` at `5e56388f` with `origin/optimal-noisy` merged in; signed commits per AGENTS.md, pushed to `origin`.
