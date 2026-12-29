# Two-block certificates in the band `L < h < 2L`: end-regime obstruction and the end-anchored candidate-head family (P3 small exact piece, #506, exactly `epsilon = 1/20`)

**Status:** research note; obstruction record and exact finite arithmetic; not Lean-checked; not independently audited; no closure claim; not a milestone-2 completion claim. It repairs the earlier misstated draft of this packet, which wrongly claimed that the fixed end pattern certifies band windows, that `k_S = floor(L/2)` in the band, and that the regime is never full at higher scales.

**Scope lock.** Issue #506 milestone 2 only, at exactly `epsilon = 1/20` symmetric substitution: primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2` (here in the band `L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. See [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No other noise rate, no general lower bound, no closure of the band or the class, and no milestone-2 completion claim.

**Sources and labels.** Imports from the accepted notes on `origin/optimal-noisy`: [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, Lemma MONO2, Proposition REG, Proposition COST, Theorem X2; audited with repairs R-TBC-1..R-TBC-5, see [two-block-certificates-506-audit.md](two-block-certificates-506-audit.md)); [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2, Corollary B3; review [band-two-block-506-review.md](band-two-block-506-review.md)); [two-block-band-506.md](two-block-band-506.md) (Lemma TBB1, Proposition TBB3; review [two-block-band-506-review.md](two-block-band-506-review.md)); [band-end-anchor-506.md](band-end-anchor-506.md) (Lemmas EA-cost, EA-select, Proposition B2-EA); and [band-end-anchor-next-506.md](band-end-anchor-next-506.md) (BEA-OBS, imported, not re-checked here). Labels: `[proved]`, `[finite check]`, `[imported]`, `[numerical]`, `[judgement]`, `[open]`.

## 1. Result

- **Band forces the end regime at the truth scale, not at every higher scale.** For `L >= 400` and `L < h < 2L`, `H_0(h) = 2L`, `k_S = klog(h)` (in particular not `floor(L/2)`), `Full(2L)` is false, and `D_S = D_end = {lambda}` (`lambda = L - 1`). At higher scales `H = 2^j L`, `Full(H)` can become true; for `L = 1000` the first full scale is `H = 8000` (`j = 3`, exact `k = 40`). The end-regime-only statement holds on the initial interval of scales where `Full(H)` is false. `[proved; finite check]`
- **The fixed end pattern is affordable but not complete in the band.** Witness B2 (`L = 1000`, `h = 1600`, `S = A^{1098} C A^{500} C`, `F = S[100,1099) = A^{998} C`, `k_S = 33`) has `c(F) = 1`, every contiguous `k_S`-mer count at least 2, and end-pattern count 2 (anchors 100 and 601). Hence the end-regime family has no certificate for `F`: `min_{P in T_{k_S}^{D_end}(F)} c(P) = 2 > 1 = c(F)`. `[finite check; imported Witness B2/Corollary B3]`
- **Where B2's two-block certificates actually live.** In the full (unaffordable at `H = 2000`) two-block family, B2's certificates are exactly the end-anchored patterns at left-block offsets `s in {481,...,497}`, i.e. spans `d = lambda - s in {502,...,518}`. The fixed end pattern (`s = 0`, `d = lambda`) has count 2. Non-end-anchored patterns all have count at least 3. The full family containing these spans becomes affordable only after `Full(H)` holds (first at `H = 8000` for `L = 1000`). `[finite check; imported Lemma TBB1, Proposition TBB3]`
- **End-anchored candidate-head family `EA_k`.** Anchoring the right block at the window end and sliding the left block gives `EA_k(W)` of size `lambda - k + 1 <= L - k`, containing B2's certificates at `s = 481,...,497` (and the failing end pattern at `s = 0`). For candidate heads only, `EA_k` is affordable by Lemma EA-cost: at most `6HL` patterns, Bernstein failure at most `3/(2048L) < 2^-12`, work at most `36HL` operations per read. At the band instance `L = 1000, H = 2000, k = 34, h = 1600, u = 3`, `m_2 = 3.70966 x 10^{10}` reads and `m_2 * 36HL = 2.67096 x 10^{18} <= 5.61737 x 10^{19}` budget (share `0.04755`). `[proved/imported budget lemma; finite arithmetic]`
- **No completeness claim.** `EA_k` is not proved complete for all band candidate heads; the later note [band-end-anchor-next-506.md](band-end-anchor-next-506.md) reports a multi-shadow band candidate head with no `EA_k` certificate (BEA-OBS, imported here, not re-run). No closure, no row-by-row exclusion, no lower bound, no milestone-2 claim.

## 2. Band arithmetic and the regime

Conventions imported from [two-block-certificates-506.md](two-block-certificates-506.md) §0. `L >= 400`, `lambda = L - 1`, `b_1(k) = ceil(k/2)`, `b_2(k) = floor(k/2)`. Define `klog(x) = max{j >= 0 : 5^j <= 4^j x} = floor(log_{5/4} x)`, `k_S = min(klog(h), floor(L/2))`, `k(H) = min(klog(H), floor(L/2))`, and `rho = 3307/3136`. The exact integer form of the regime test is

```
Full(H)  :  L * 3307^{k(H)} * bitlen(H L) <= 32 * H * 3136^{k(H)}.
```

`H_0(h)` is the least `2^j L >= h` with `j >= 1`. `D_full(k) = {k+1,...,lambda}`, `D_end = {lambda}`. The truth's family is `D_S = D_full(k_S)` if `Full(H_0(h))`, else `D_end`; the algorithm's family at scale `H` is `D(H) = D_full(k(H))` if `Full(H)`, else `D_end`. The end pattern of a `lambda`-window `F` is the `(k,lambda)`-pattern at offset 0, `E_k(F) = F|_{[0,b_1(k)) union [lambda-b_2(k),lambda)}`.

**Lemma B1 (band forces the end regime at the truth scale; repaired).** `[proved; finite check]` Let `L >= 400` and `L < h < 2L`. Then:

1. `H_0(h) = 2L`, and `k_S = klog(h) <= floor(L/2)`; in particular `k_S` is not `floor(L/2)` in general.
2. `Full(2L)` is false for every `L >= 400`.
3. `D_S = D_end = {lambda}`. Also `D(H) = D_end` at every scale `H = 2^j L >= H_0(h)` with `Full(H)` false, an initial interval of scales by Proposition REG. At higher scales where `Full(H)` holds, `D(H) = D_full(k(H))`; the end-regime-only statement does not extend to those scales.

*Proof.* Since `L < h <= 2L - 1`, `H_0(h) = 2L`. For `L >= 400`, `klog(2L) <= log_{5/4}(2L) <= L/2` (at `L = 400`, `klog(800) = 29 <= 200`, and `ln(2L)/ln(5/4) - L/2` is decreasing for `L >= 400`), so `k_S = min(klog(h), floor(L/2)) = klog(h)`. Dividing `Full(2L)` by `L` gives `rho^{k(2L)} bitlen(2L^2) <= 64`. At `L = 400`, `k(2L) = k(800) = 29`, `bitlen(320000) = 19`, and `rho^{29} * 19 = 88.6012... > 64` (exact ratio `1.384394...`). For larger `L`, `k(2L)` and `bitlen(2L^2)` are nondecreasing and `rho > 1`, so the left side stays above 64. Hence `Full(2L)` is false, and `D_S = D_end`. At scales with `Full(H)` false, `D(H) = D_end`; by Proposition REG (`Full(2^j L)` implies `Full(2^{j+1} L)`) these scales form an initial interval. `q.e.d.`

For `L = 1000`, the exact values are: `H = 2000` (`j = 1`), `k = klog(2000) = 34`, `Full(2000)` false (ratio `1.9953...`); `H = 4000` (`j = 2`), `k = klog(4000) = 37`, `Full(4000)` false (ratio `1.2256...`); `H = 8000` (`j = 3`), `k = klog(8000) = 40`, `Full(8000)` true (ratio `0.7513...`), the first full scale. Some earlier notes list `k(4000) = 36` and `k(8000) = 39`; those values are off by one relative to the definition `klog(x) = max{j : (5/4)^j <= x}`. The `Full` truth values and the first full scale `j = 3` are unchanged. `[finite check]`

## 3. End-regime obstruction: the fixed end pattern fails in the band

The end-regime family at truth scale is `T_{k_S}^{D_end}(F) = {contiguous k_S-mers of F} union {E_{k_S}(F)}`. By Lemma C2(1), every sub-pattern `P` of an occurring window `F` has `c(P) >= c(F) >= 1`. Hence `P` certifies `F` iff `c(P) = c(F)`. A count-0 pattern cannot occur for a window of `S`; count 0 arises only for an absent string, e.g. a candidate head `U` with `c(U) = 0` (Lemma RF(4)).

**Witness B2 (band SHADOW obstruction).** `[imported from band-two-block-506.md; finite check]` Take `L = 1000`, `lambda = 999`, `h = 1600` (so `L < h < 2L`), `S = A^{1098} C A^{500} C`, `k_S = 33`, `b_1 = 17`, `b_2 = 16`, and `F = S[100, 1099) = A^{998} C`. Then:

1. `S` is primitive, and `F` is non-run (smallest period `999 > tau = p_R(1000) = 249`).
2. `c(F) = 1` (only anchor 100).
3. Every contiguous `k_S`-mer of `F` has count at least 2: the distinct ones are `A^{33}` (count 1534) and `A^{32} C` (count 2).
4. The end pattern `E_{33}(F) = F|_{[0,17) union [983,999)}` (`A^{17}` then `A^{15} C`) has count 2, at anchors 100 and 601.
5. Therefore `min_{P in T_{33}^{D_end}(F)} c(P) = 2 > 1 = c(F)`: `F` has no certificate in the end-regime family (Corollary B3). At the algorithm scale `H_0 = 2000`, `k(H_0) = 34` and the end pattern `A^{17}` then `A^{16} C` also has count 2.

This directly disproves the earlier draft's claim that the fixed end pattern is "typically" a certificate in the band, and its claim that `k_S >= floor(L/2)` makes the end pattern half the window. Here `k_S = 33` is far below `floor(L/2) = 500`, and the end pattern is only `k_S` columns; moreover the shadow at anchor 601 defeats it even though `F` occurs once.

A sufficient condition for the fixed end pattern is unshadowed right block: writing `R = F[lambda - b_2, lambda)`, if `c(R) = c(F)` then `c(F) <= c(E_k(F)) <= c(R) = c(F)`, so `E_k(F)` certifies `F` (Lemma EA-rightblock, imported from [twoblockcertsband-506.md](twoblockcertsband-506.md)). B2 is shadowed: its right block `A^{15} C` already has count 2, and the left block also matches at anchor 601 for the end pattern.

## 4. Location of B2's certificates and the affordability gap

**Lemma TBB1 (B2 certificates are exactly end-anchored, offsets 481..497).** `[imported from two-block-band-506.md; finite check]` For B2 with `k = k_S = 33`, a two-block `(k,d)`-pattern at offset `s` has cyclic count 1 iff `s + d = lambda` (end-anchored) and `481 <= s <= 497`. Equivalently the certifying spans are `d in {502,503,...,518}`.

- The fixed end pattern (`s = 0`, `d = lambda = 999`) has count 2.
- Every non-end-anchored pattern has `s + d <= lambda - 1 = 998`, so its largest column is `s + d - 1 <= 997`. Every required letter is then `A`, and the first `A`-run of `S` has length `1098 > 997`; anchors `0, 1, 2` all match, so the count is at least 3.
- Among end-anchored patterns, the right block is always `A^{15} C`, anchored at `y = 100` and `y = 601`. The left block `A^{17}` at `601 + s` matches iff `601 + s + 16 <= 1097` (`s <= 480`) or `601 + s >= 1099` (`s >= 498`). For `481 <= s <= 497` it straddles the separator `C` at 1098, so anchor 601 fails and only anchor 100 remains. `q.e.d.`

**Proposition TBB3 (affordability gap).** `[imported from two-block-band-506.md; finite check]` For `L = 1000`, `Full(2000)` and `Full(4000)` are false while `Full(8000)` is true; the full family `D_full(k(H))` containing spans `502,...,518` is affordable only when `Full(H)` holds. The cheapest B2 certificate has span 502, which exceeds `10 * k_S = 330`. At the truth scale `H_0 = 2000` and at `H = 4000`, `D(H) = D_end`, so the certificates are not in the tested family. At `H = 8000` the full family becomes affordable; the span-`502..518` patterns persist by the containment step of Lemma C2(1) (not by Lemma MONO2, which requires an initial certificate in `T_{k_S}^{D_S}`). This does not put B2 into `XREP-2`'s class: clause (R1-2)/(KR2μ) is evaluated at `k_S` and `D_S`, and B2 fails it because `T_{33}^{D_end}(F)` has no certificate. No `C_506(1000)` membership is claimed for B2.

## 5. The end-anchored candidate-head family `EA_k`

**Definition.** For a `lambda`-window `W` and `k < lambda`, let

```
EA_k(W) := { W|_{[s,s+b_1(k)) union [lambda-b_2(k),lambda)} : 0 <= s <= lambda - k }.
```

Thus the right block is anchored at the window end and the left block slides; the fixed end pattern is the member `s = 0`. The family has size `lambda - k + 1 = L - k <= L` and lies in the full two-block family `T_k^{D_full(k)}(W)` (offset `s`, span `lambda - s`), not in the end-regime family `T_k^{D_end}(W)`.

**Lemma EA-cost (candidate-head end-anchored sample/work).** `[proved in band-end-anchor-506.md; finite arithmetic]` Fix scale `H = 2^j L >= h` and `k = k(H)`. Let `Q_EA(H)` be the end-anchored natural-placement patterns of all candidate heads that `XREP-2` may query: at most `3V` heads (`V = 2H`) and at most `L - k` offsets each, so `|Q_EA(H)| <= 3V(L-k) <= 6HL`. With the `XREP-2` sample size `m_2 = B(k, e_2, 8192 H L^2)`, `e_2 = 1/(5H)`, the uniform Bernstein event `(G_EA)` fails with probability at most

```
|Q_EA(H)| * 2/(8192 H L^2) <= 12 H L/(8192 H L^2) = 3/(2048 L) < 2^{-12}   (L >= 400).
```

The per-read work for all offsets of one head is `3L + 3(L-k)` (one prefix-sum pass plus 3 operations per span), so all candidate heads cost at most `3V(3L + 3L) = 36 H L` operations per read. For the band instance `L = 1000, H = 2000, k = 34, h = 1600, u = 3`:

- `m_2 = 3.7096628 x 10^{10}` reads;
- `36 H L = 72,000,000` operations per read;
- total `m_2 * 36 H L = 2.67096 x 10^{18}`;
- budget `c_X2 * c_B * h^4 * u = 1.5 x 10^{11} * (1/52500) * 1600^4 * 3 = 5.61737 x 10^{19}`;
- share `0.047548`; and the union-bound failure `3/(2048*1000) = 1.4648 x 10^{-6} < 2^{-12}`.

**Lemma EA-select.** `[proved in band-end-anchor-506.md]` On `(G_EA)`, for a candidate head `U`: if some `Q in EA_k(U)` has `c(Q) = c(U)`, then the minimum-mean member has `c(Q) <= c(U) + 2H e_2 < c(U) + 1`, hence `c(Q) = c(U)` and it is a certificate; if some member has count 0, a member of mean at most `e_2` has true count 0 and refutes `U`. The selected offset is data-chosen, while the uniform event covers the fixed family.

**Proposition B2-EA.** `[imported from band-end-anchor-506.md; finite check in block B]` On B2 (`k = 33`), `EA_{33}(F)` contains certificates exactly at `s = 481,...,497`; the fixed end pattern (`s = 0`) fails; the start-anchored family (left block at offset 0, right span varying) contains no certificate (every member has count at least 2).

**Limits.** This packet proves no general completeness of `EA_k` for band candidate heads and no refutation completeness for false passes. Indeed [band-end-anchor-next-506.md](band-end-anchor-next-506.md) reports (BEA-OBS, independently audited, imported here and not re-run) the band word `S = A^{1000} C A^{300} C A^{200} C` (`L = 1000`, `h = 1503`) and its candidate head `U = A^{998} C` (`c(U) = 1`, right-block count `3`) with no `EA_k` certificate: every offset `s` has count at least 2. `[imported]` Thus `EA_k` is not complete in the band either. `[open: an affordable complete band mechanism]`

## 6. Accepted witnesses at `L = 1000` are not in the band

The witnesses listed in [two-block-certificates-506.md](two-block-certificates-506.md) §6 all have `h > 2L = 2000`, so none is a band witness; all are in the full regime at `H_0 = 8000` (imported facts):

| Word | `h` | `k_S` | `H_0` | regime at `H_0` | in band? | certificate facts |
| --- | --- | --- | --- | --- | --- | --- |
| `SAMECTX` | 7724 | 40 | 8000 | full | no | 62 uncertified windows, 62 end-pattern certificates |
| `SHADOW` | 6603 | 39 | 8000 | full | no | one window certified by offset 378, span 621; end-pattern count 2 |
| `SHADOW'` | 6603 | 39 | 8000 | full | no | 0 uncertified windows; false head refuted at offset 378, span 621 |
| `O2` | 7000 | 39 | 8000 | full | no | 204 windows, 204 end-pattern certificates |

## 7. Verifier

[verify_506_bl_twoblock_bandL.py](verify_506_bl_twoblock_bandL.py) is a standard-library finite verifier (`python3 -I`). Default mode prints `OK: verify_506_bl_twoblock_bandL.py passed (A,B,C,L)` and exits 0. `--mutate` injects one false variant per block, expects every block to catch it, prints `MUTATE: FAIL block ...` lines and exits 1 when all four are caught (exits 2 if any mutation escapes). Blocks:

- **[A]** Band/regime arithmetic: exact `klog` and `Full(H)` in integer arithmetic; `L = 1000` values `k(2000) = 34`, `k(4000) = 37`, `k(8000) = 40`; `Full(2000) = Full(4000) = false`, `Full(8000) = true`; `Full(2L)` false exhaustively for `L = 400..20000` and sampled up to `10^6`; the `L = 400` anchor (`k = 29`, `bitlen = 19`, `rho^29 * 19 > 64`); monotonicity of `k(2L)` and `bitlen(2L^2)` on a finite range.
- **[B]** Witness B2: band, primitivity, non-run period, `c(F) = 1`, contiguous `k_S`-mer counts (`A^{33}`: 1534, `A^{32} C`: 2, minimum 2), end-pattern count 2 at anchors `[100, 601]`, algorithm-scale `k = 34` end-pattern count 2, exhaustive end-anchored certificate set `s in [481, 497]`, and exhaustive check of all non-end-anchored pairs (every one matches at anchors 0, 1, 2, hence count at least 3).
- **[C]** `EA_k` cost arithmetic: bound `|Q_EA| <= 6 H L`, union-bound failure `3/(2048 L) < 2^{-12}`, `m_2` in `(3 x 10^{10}, 5 x 10^{10})`, `36 H L`, total work versus budget with share in `(0.04, 0.06)`.
- **[L]** Every relative markdown link in this note resolves from `docs/research/` (the note and its targets are located relative to the verifier's own directory, not a guessed repository root).

Not checked here: the imported theorem proofs, `C_506(1000)` membership for B2, full sample-size runs, `BEA-OBS` (not re-run), or any Lean statement.

## 8. Scope and non-claims

- No closure of the band `L < h < 2L`, of `H_X2(L)`, or of the class, and no milestone-2 completion claim. No change to the 5% symmetric substitution model or any other noise rate.
- No claim that B2 lies in `C_506(1000)`, that B2 is outside every proposer row, or that no other affordable band mechanism handles B2.
- No claim that the fixed end pattern certifies every band window; it is explicitly refuted by B2 (and fails whenever the right block or the full pattern is shadowed).
- No claim that `EA_k` is complete or that it refutes all false passes for all band candidate heads; BEA-OBS is an imported obstruction to completeness.
- No general lower bound, no exact leading constant claim, and no editing of accepted merged notes.
- Evidence classes are kept separate: arithmetic/combinatorial proofs and imported lemmas are `[proved]`; B2/TBB1/EA-cost finite arithmetic is `[finite check]`; B2 counts, witness-table facts, and BEA-OBS are imported/numerical facts as cited; the open status of a complete affordable band mechanism is `[open]`.

## 9. Ledger

- **Question.** What is actually proved for two-block certificates in the band `L < h < 2L` (issue #506, milestone 2, exactly `epsilon = 1/20`), and what was wrong in the earlier band-`L` packet?
- **Result.** At the truth scale `H_0(h) = 2L`, the band forces `D_S = D_end = {lambda}` (Lemma B1), so the only affordable two-block pattern is the fixed end pattern; by Witness B2 that pattern fails on the band window `F = A^{998} C` (`c(F) = 1`, end-pattern count 2, contiguous `k_S`-mer minimum 2), and B2's actual certificates are end-anchored offsets `481..497` (spans `502..518`) in the unaffordable full family. The end-anchored candidate-head family `EA_k` is affordable by Lemma EA-cost and contains B2's certificates, but is not known complete and is obstructed by BEA-OBS; no closure or milestone-2 claim is made.
- **Epistemic class.** `[proved]`/`[imported]` Lemma B1 and the cited Lemma C2/REG/COST; `[finite check]` all B2 and two-block-family counts and the exact band/regime/budget arithmetic in the verifier; `[imported]` Witness B2/Corollary B3, TBB1/TBB3, EA-cost/EA-select, BEA-OBS; `[open]` completeness of `EA_k`, band closure.
- **Assumptions.** Scope lock #506 milestone 2, exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truth, `L >= 400`, band `L < h < 2L`; the band instance is `L = 1000`, `h = 1600`; no `C_506` membership claim for B2.
- **Evidence.** Re-run `python3 -I docs/research/verify_506_bl_twoblock_bandL.py` (`OK`, exit 0) and `--mutate` (caught four of four, exit 1); `python3 scripts/check-research-docs.py` passes; cited notes and audits.
- **Failed approaches.** Treating the fixed end pattern as a complete band certificate (fails on B2); treating `k_S = floor(L/2)` or the end pattern as half the window (false: `k_S = 33` for `L = 1000, h = 1600`); saying the regime is never full in the band (false at higher scales, e.g. `H = 8000` for `L = 1000`); using `k(4000) = 36` or `k(8000) = 39` (off by one); claiming the accepted `L = 1000` witnesses are in the band (they have `h > 2L`).
- **Recommended next packet.** Prove or refute completeness of an affordable band candidate-head mechanism (for example, whether some extension of `EA_k` or a different data-chosen family covers multi-shadow heads like BEA-OBS), or produce a band-safe certificate/obstruction statement; keep it small, finite-checked, and without closure claims.
- **Branch/commit.** Branch `research/506-s51-bl-twoblock-bandL-repair-20261229`; commit recorded in git history on that branch.
