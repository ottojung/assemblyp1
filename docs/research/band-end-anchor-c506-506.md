# Band multi-shadow witness: C_506 membership, full two-block obstruction, and an explicit three-block certificate (#506, exactly `epsilon = 1/20`)

Status: small exact note; not independently audited; not Lean-checked. 2026-12-27, written against `origin/optimal-noisy` at `f402b8a5`. It uses [band-end-anchor-next-506.md](band-end-anchor-next-506.md) (Witness BEA-OBS, multi-shadow EA obstruction), [band-end-anchor-506.md](band-end-anchor-506.md) (EA/SA definitions, Lemma EA-select), [primary-regime-next-506.md](primary-regime-next-506.md) (Lemma PR1), [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2), [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, (KR2μ), (R1-2), XREP-2 parameters), [composition3-promise-506.md](composition3-promise-506.md) §1.1 (definition of `C_506(L)`) and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Every claim is labelled [proved], [numerical] or [judgement]. Links are relative to `docs/research/`.

## Question

[band-end-anchor-next-506.md](band-end-anchor-next-506.md) introduced Witness BEA-OBS, a primitive band word with a run-exit candidate head whose end-anchored family `EA_k` has no certificate, and its audit left two points open: whether the witness lies in `C_506(1000)`, and whether any affordable test handles the multi-shadow cover. This note answers the first point affirmatively and records two consequences for the second:

1. `S = A^{1000} C A^{300} C A^{200} C` lies in `C_506(1000)` [proved, with finite graph data checked by the verifier].
2. For `U = A^{998} C`, not only `EA_k(U)` at `k = 34` and `k_S = 32`, but **every two-block pattern of `U`** with the XREP-2 block lengths `(ceil(k/2), floor(k/2))` has cyclic count at least 2 [proved + numerical exhaustive check of the EA offsets].
3. `U` nevertheless has an explicit 34-point **three-block** certificate `P*` with cyclic count 1 [proved + numerical check]; a single fixed `k`-point pattern per candidate head has the same per-read order as the end pattern [judgement], though this note gives no general selection rule.

No band closure, proposer row, completeness theorem or milestone-2 completion is claimed.

## 0. Conventions

As in [two-block-certificates-506.md](two-block-certificates-506.md) §0 and [band-end-anchor-next-506.md](band-end-anchor-next-506.md) §0 [imported, audited]. `L = 1000`, `lambda = L - 1 = 999`, band `L < h < 2L`, `H_0(h) = 2L = 2000`, `k = k(2L) = klog(2000) = 34`, `b_1 = b_2 = 17`, `k_S = klog(h) = 32`, `b_1^S = b_2^S = 16`. For a `lambda`-window `U`,
`EA_k(U) = { U|_{[s,s+b_1) union [lambda-b_2,lambda)} : 0 <= s <= lambda - k }`, and `c(Q)` is the cyclic count in `S`. `C_506(L)` is the class of primitive circular words of length `h >= L` whose own-length `L`-spectrum fibre is a singleton ([composition3-promise-506.md](composition3-promise-506.md) §1.1 [imported]). The de Bruijn multigraph `G_S` has one vertex per distinct `(L-1)`-window and one edge per occurrence of an `L`-window from its prefix to its suffix; words with the same `L`-spectrum are the Euler circuits of `G_S`.

## 1. Witness BEA-OBS lies in `C_506(1000)`

**Proposition BEA-C506 (spectrum singleton membership).** [proved; finite data in verifier [B]] Let
`S = A^{1000} C A^{300} C A^{200} C` (`h = 1503`). Then `S` is primitive and `S in C_506(1000)`.

*Proof.* The three `C` positions are `{1000, 1301, 1502}`. Since `h = 1503 = 9 * 167`, a nontrivial period divisor `d` would make this three-element set invariant under translation by `d`; the only possible nontrivial order on three points is `3`, i.e. `d = 501`, but `{1000,1301,1502} + 501 = {1501,299,500} mod 1503 != {1000,1301,1502}`. Hence `S` is primitive.

For the spectrum, the verifier enumerates the `h = 1503` cyclic `L`-windows and `(L-1)`-windows of `S` and finds:

- all `1503` cyclic `L`-windows are distinct, so `G_S` has `1503` distinct edge labels (one per position);
- there are `1502` distinct `(L-1)`-windows: every vertex has in-degree and out-degree `1`, except the single vertex `v = A^{999}`, which has in-degree and out-degree `2`;
- the two out-edges of `v` are the loop `e_0 = A^{1000}` and `e_1 = A^{999} C`; every other vertex has out-degree `1`.

Any Euler circuit of `G_S` contains `e_0` once, so it can be rotated to start with `e_0`. After `e_0` the walk is back at `v`, and its only unused out-edge there is `e_1`; from then on every new vertex has a unique unused out-edge, so the continuation is forced. The verifier traces this forced walk and finds that it uses all `1503` edges and returns to `v` (and the same cyclic order is obtained when starting with `e_1`, since `e_0` and the long cycle are traversed as two blocks at `v`). Hence `G_S` has exactly one Euler circuit up to cyclic rotation. Therefore every circular word with the same own-length `L`-spectrum is a rotation of `S`, i.e. `S in C_506(1000)`. ∎

[proved] This settles the `C_506(1000)` membership question for the exact witness of [band-end-anchor-next-506.md](band-end-anchor-next-506.md). It does not claim membership in `H_X2` (clauses such as `(R1-2)` and `(R3X)` are not checked here).

## 2. The multi-shadow obstruction and the full two-block family

**Proposition BEA-EA2 (no two-block certificate for the multi-shadow head).** [proved; numerical counts in verifier [C]] For `S` as above, `lambda = 999`, `U = A^{998} C`:

1. `U` is the run-exit candidate head of the long `A`-run (phase window `A^{999}`, exit letter `C`) and `c(U) = 1`, with unique anchor `y = 2`; the true arrow satisfies `c(A^{999} C) = 1`.
2. The XREP-2 existence pattern `B_{0,C}` on columns `[0,k) union [lambda-k,lambda) union {lambda}` has cyclic count `3` at both `k = 34` and `k_S = 32`, so the run-exit existence test passes on the exact oracle and on `(G_B)` at the truth scale.
3. For `k = 34` (`b_1 = b_2 = 17`), the end anchor `R = U|_{[982,999)} = A^{16} C` has `c(R) = 3`, with window anchors `{2, 303, 504}`. For `k_S = 32` (`b_1^S = b_2^S = 16`), the end anchor `A^{15} C` also has anchors `{2, 303, 504}` and count `3`.
4. At `k = 34`, over all `966` offsets `s = 0,...,965`, the counts `c(P_s(U))` for `P_s in EA_k(U)` have histogram `{3: 915, 2: 51}`: no value is `1` and none is `0`. At `k_S = 32`, over all `968` offsets `s = 0,...,967`, the histogram is `{3: 920, 2: 48}`, again with no `1` and no `0`. Hence `EA_k(U)` and `EA_{k_S}(U)` contain neither a certificate nor a refutation.
5. **No two-block pattern of `U` has count 1.** Let `P` be any two-block pattern of `U` with XREP-2 block lengths `(b_1,b_2) = (17,17)` (at `k = 34`) or `(16,16)` (at `k_S = 32`), offset `s >= 0` and span `d in (k, lambda]`, i.e. `P = U|_{s + ([0,b_1) union [d-b_2,d))}` with `s + d <= lambda`. If `P` omits column `lambda - 1 = 998` (the unique `C` of `U`), all its letters are `A` and its largest column is at most `997`; then anchors `y = 0, 1, 2` all match, because `S[0..999] = A^{1000}` and `y + 997 <= 999`. Thus `c(P) >= 3`. If `P` contains column `998`, it cannot lie in the left block (`s + b_1 - 1 = 998` would force `s = 982` and `d <= 17 < k`); it must be the last column of the right block, so `s + d = lambda` and `P` is an `EA_k(U)` member (or, at the boundary `d = k`, a contiguous `k`-mer of `U`). The EA histograms in (4), together with `c(A^{33} C) = c(A^{31} C) = 3` at the boundary, give `c(P) >= 2`. In both cases `c(P) >= 2 > 1 = c(U)`. ∎

[proved] Part (5) is the obstruction at the full two-block-family level for the fixed XREP-2 block shape: unlike B2 (where certificates occur at spans `502..518`), here no span `d` helps at all. The count computations of (1)-(4) are exact finite scans; the structural argument of (5) reduces every two-block case to (4). [numerical] The counts are reproduced in verifier [C].

[proved + judgement] The multi-shadow cover of [band-end-anchor-next-506.md](band-end-anchor-next-506.md) is therefore a genuine obstruction to any two-block test for `U`, not merely to the `EA_k` sliding subfamily: every two-block pattern has count at least 2 while `c(U) = 1`.

## 3. An explicit three-block certificate

**Proposition BEA-P3 (a 34-point three-block certificate for `U`).** [proved; finite check in verifier [D]] Let `U = A^{998} C` and let `P*` be the 34-column sub-pattern of `U` with three contiguous blocks

`B_1 = [487, 500)`,  `B_2 = [688, 701)`,  `B_3 = [991, 999)`  (lengths `13, 13, 8`; total `34`).

Then `c(P*) = 1`, with unique anchor `y = 2`. Hence `P*` is a three-block certificate for `U` in the band truth `S`.

*Proof.* `P*` is a sub-pattern of `U`. Its right block `B_3` contains column `998`, where `U[998] = C`; every anchor `y` of `P*` therefore satisfies `S[y + 998] = C`, giving only `y in {2, 303, 504}`. At `y = 2`, all columns match because `U` occurs at `y = 2`. At `y = 303`, column `697 in B_2` maps to `303 + 697 = 1000`, which is a `C` of `S`, while `U[697] = A`; so `y = 303` fails. At `y = 504`, column `496 in B_1` maps to `504 + 496 = 1000`, also a `C`, while `U[496] = A`; so `y = 504` fails. Thus the only anchor is `y = 2`, and `c(P*) = 1`. ∎

[proved] The certificate uses exactly `k = 34` points (the same point budget as the end pattern). [judgement] If a single fixed `k`-point pattern per candidate head were selected, checking it on one read would cost `k` comparisons per head, the same order as the end-pattern check (`k` per read per head) already counted in the end-regime work of [two-block-certificates-506.md](two-block-certificates-506.md) §5. But `P*` is an explicit witness-specific choice of three offsets; this note does not give a general data-chosen rule or a proposer row selecting such three-block patterns for arbitrary band candidate heads.

## 4. Scope and non-claims

[proved] This note establishes only:

- `S in C_506(1000)` for the exact band witness BEA-OBS;
- the exact EA counts at `k = 34` and `k_S = 32`, and the full two-block-family count lower bound `c(P) >= 2` for the XREP-2 block shape;
- the explicit 34-point three-block certificate `P*` of `U` with `c(P*) = 1`.

It does **not** claim:

- that `S in H_X2` or that any of `(R1-2)`, `(R3X)`, `(R4)`, `(R5)`, `(R6+)` holds;
- that a general affordable three-block family (or proposer row) covers all band candidate heads, or that the doubly-anchored family of [three-block-next-506.md](three-block-next-506.md) handles `U`;
- that `EA_k` is unusable in general, that the band `L < h < 2L` is closed, or that any lower bound or milestone-2 completion follows;
- any other noise rate or length regime; no Lean formalization is added.

[judgement] The witness shows that multi-shadow `EA_k` failure can happen inside `C_506(1000)` and even for every two-block pattern of the fixed XREP-2 shape, while a small explicit three-block pattern still certifies the head once its offsets are chosen. The open question is the selection rule for such patterns on arbitrary band candidate heads, not certifiability of this explicit head.

## 5. Verifier

[verify_506_band_end_anchor_c506.py](verify_506_band_end_anchor_c506.py) (standard library, `python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim in every block, prints `MUTATE: FAIL`, and exits 1.

Blocks:
- **[A]** Band/regime arithmetic: `L = 1000`, `h = 1503`, `lambda = 999`, `k(2L) = 34`, `k_S = 32`, block splits `(17,17)` and `(16,16)`, `Full(2L)` false.
- **[B]** `C_506(1000)` membership: primitivity; all `1503` cyclic `L`-windows distinct; `1502` distinct `(L-1)`-vertices with unique degree-2 vertex `A^{999}` and forced Euler tour using all edges; cyclic tours from both out-edges of `A^{999}` coincide up to rotation.
- **[C]** Two-block obstruction: `c(U)=1`, `c(A^{999} C)=1`, existence pattern count 3 at both scales; right-anchor anchors `{2,303,504}`; EA histograms `{3:915,2:51}` and `{3:920,2:48}`, no count 1 or 0; contiguous boundary `k`-mer counts; all-`A` two-block lower bound data.
- **[D]** Three-block certificate: `P*` has 3 blocks, 34 distinct columns, count 1, unique anchor `2`, and explicit shadow failures at columns `697` (anchor `303`) and `496` (anchor `504`).
- **[L]** Every relative link in this note resolves from `docs/research/`.

## Ledger

- **Question.** Settle `C_506(1000)` membership of the band multi-shadow witness BEA-OBS, and determine whether the obstruction extends past `EA_k` or whether any small explicit certificate handles its head.
- **Result.** Proposition BEA-C506: `S = A^{1000} C A^{300} C A^{200} C` is primitive and lies in `C_506(1000)` (unique cyclic Euler tour of `G_S`). Proposition BEA-EA2: `U = A^{998} C` has `c(U) = 1`, passes the existence test at both scales; `EA_k(U)` has no certificate at `k = 34` (histogram `915` threes, `51` twos) or `k_S = 32` (`920` threes, `48` twos); and no two-block pattern with XREP-2 block shape has count 1. Proposition BEA-P3: the explicit 34-point three-block pattern `P* = U|_{[487,500) union [688,701) union [991,999)}` has count 1 at anchor `2`.
- **Epistemic class.** [proved] de Bruijn-graph singleton-spectrum argument, full two-block case split, explicit three-block anchor argument. [numerical] exact cyclic window/count computations, verified exhaustively by the finite verifier. [judgement] affordability remark (single fixed pattern per head) and open selection-rule interpretation. No closure, proposer, or milestone-2 completion claim.
- **Assumptions.** Scope lock #506 (`epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths, band `L < h < 2L`, common `L`, XREP-2 parameter conventions); `L = 1000` witness instance.
- **Evidence.** `python3 -I docs/research/verify_506_band_end_anchor_c506.py` prints `OK`; `--mutate` prints `MUTATE: FAIL`; existing `verify_506_band_end_anchor_next.py` and `verify_506_two_block_certificates.py` unaffected; `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** None new; the note checks the existing BEA-OBS witness rather than searching for a different obstruction. The attempt to certify `U` by any two-block pattern is ruled out in Proposition BEA-EA2(5).
- **Recommended next packet.** Either give a small explicit data-chosen/affordable three-block (or other) selection rule that certifies multi-shadow band candidate heads in `C_506`, or prove that no such rule of a specified shape exists; separately check whether `BEA-OBS` fails `(R1-2)` and how its class obligations interact with the end-regime restriction.
- **Branch/commit.** `research/506-s51-two-block-cert3-20261226` (this commit).
