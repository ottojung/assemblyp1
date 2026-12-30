# Two-block certificates audit: balanced two-block patterns for epsilon=1/20, #506 M2

**Status:** audited; not Lean-checked.  Audit repairs: R-TBC-1..R-TBC-5 (2026-12-25).

**Question.**  `XREP`-KRμ and `XREP-RM`-R1 need every `(L-1)`-window to contain a contiguous pattern of at most `k_S` letters with the window's count.  `SAMECTX`, `SHADOW` and `O2` fail this but are in `C_506`.  Generalise to two-block certificates; find a search that fits `O(nL)`; state and prove a theorem with read constant, failure probability, worst-case `O(nL)` and containment of `H_RM`; place the witnesses; state what remains.

**Result.**

1. **Lemma C2** (this note, proved by brute force): any sub-pattern with the window's count is a certificate, and the least count over any family containing one is the window's count.  **Lemma MONO2** (this note, proved): two-block certificates persist from `k_S` to `k(H)` with spans fixed and blocks grown inward.

2. **Search.**  Anchoring the first block at the least-count `k`-mer is incomplete (**Proposition ANCH**: explicit word, random census).  Along an arrow every placement but one per span is inherited (**Lemmas INH, HD**), so the full family costs `|D| <= L` new estimates per vertex.  **Proposition COST**: affordable iff `Full(H)`, which holds for `H >= (L log(HL)/32)^{1.31}` roughly, never in the band (`L < h <= 2L`).  The brief's exponent `1.48` is `1.91` for full `k`-letter blocks and `1.31` for the half-length blocks used here.  The end pattern is affordable at every scale.

3. **Refutation.**  **Lemma RF** and (R3X): false passes of the existence test are refuted by a two-block pattern of count 0 or killed by zero head flow.  ISO implies (R3X).

4. **Theorem X2** (this note, proved): Both branches of `XREP-2` satisfy (B1) and (B3): each receives only `n`, `L`, `u` and the reads, and runs in worst-case `O(nL + L)` word-RAM work on every input.  For every `L >= 400`, every integer `u >= 3` and every `n` at which `H_0` is affordable, branch `s` outputs a rotation of `S` with probability at least `1 - 2^-u` for every `S in H_X2s(L)`, and branch `m` does so for every `S in H_X2m(L)`.  With `c_X2 = 1.5 x 10^11` (exact maximum `1.16819 x 10^11` at `(512,2)`; majorant `1.4066 x 10^11`), both are raw-complete on `H_X2(L) ⊇ H_RM(L)`, block failure at most `3 * 2^-10`, failure at most `2^-u`, one word each.

5. **Witnesses** (this note, verified at `L = 1000`): `SAMECTX` (62 stretches certified by end patterns), `SHADOW` (one stretch, certified by blocks 621 letters apart; its failed ISO is harmless, because the medium run ends with the same letter as the long run), `SHADOW′` (ISO fails, the false proposal is refuted; the medium run ends with `G`), `O2` (204 stretches, end patterns).  All four are in `H_X2` and outside `H_RM`.

6. **Obstructions** (this note, proved):  **Proposition MB** (`m` spread near-copies need `m` blocks; witness `O3` in `C_506`).  `SHADOW`-type windows are open in the end regime, in particular in the band.  Unrefutable false heads remain.  `BAL`, `TWO`, `HIGH-P`, (R2), (R5), (R6+) and `h = L` are unchanged.

**Epistemic class.**

* [proved]: Lemmas C2, MONO2, INH, HD, RF, FR′; Propositions REG, ANCH (by exhibited word), COST (arithmetic), CONT2, SC-X2, MB; Theorem X2; the band statement `Full(2L)` false for `L >= 400`; the outside-row statements for `SHADOW′` from the computed facts.
* [proved, imported, audited]: `XREP-RM` (Theorem RM, its events and constants, Lemmas TB, HF, GI′, MK′ first part, MONO′), `XREP-R` (Lemmas ST, FL, SC), `XREP′` (Lemmas XR1, FR, UNIT), the audit R-XU-1 argument behind Lemma FR′, `LMARK` Lemma KR1, Lemma S, `X5`.
* [numerical]: every fact about `SAMECTX`, `SHADOW`, `SHADOW′`, `O2`, `O3`, `BAL`, `TWO` at `L = 1000`; the first full scales; the brute-force and census counts; the oracle runs.
* [judgement]: the plain descriptions; that indexing by the first block does not help in the worst case; that no band witness outside every row is known; the remarks on `kappa = 64` and on `r`-block costs.

**Audited** (PASS with repairs R-TBC-1..R-TBC-5; see review two-block-certificates-506-review.md); not Lean-checked.

**Evidence.** The proofs above; the verifier `verify_506_bl_balanced_twoblock_certificates_audit.py` (`OK`, 10 blocks; `--mutate` fails); the audited notes medium-and-dominant-runs-506.md and its review, periodic-run-counts-506.md, long-exact-repeat-proposer-506.md with xrep-unit-free-506-review.md, long-genome-marker-proposer-506.md; composition3-promise-506.md (C_506, X5); almost-constant-proposer-506.md (Lemma S); tournament-composition-506.md (raw completeness).

**Failed approaches.**

* Least-count `k`-mer as the first block, scan the second (the brief's suggestion). Incomplete (Proposition ANCH).
* Blocks of `k` letters each (`2k` points). Correct, but variance `rho^{2k}` moves the full family's threshold from exponent 1.31 to 1.91, and even the end pattern costs a factor `rho^k` more.
* Fresh rows at every vertex. `L^2/2` estimates per vertex: about `L/2` times the inherited cost.
* Indexing reads by block-1 occurrence. Unbiased only up to `R^k 59^{-(j_0+1)}` per read, and no gain where runs give every read a near-occurrence.
* Using the existence test's count as the arrow count. Wrong by the number of shadowed matches (Lemma TB). Head flow is exact once the head is certified.

**Recommended next packet.**

1. Three-block certificates at fixed spans for `O3`-type truths, with `r`-block costs per Proposition MB, and the question whether `m` spread near-copies at growing `m` are identifiable by another route (they have `dmin = 1`).
2. The band: a cheaper family than all spans for `h <= 2L`: spans from the data, for example spans at which the existence test or the disagree, or a test anchored at the run's start for `SHADOW`-type heads.
3. Meters for `BAL` and `TWO` (`XREP-RM`'s next packets 2 and 3), which certificates do not touch.

**10. Two-block certificates in the band `L < h < 2L`** [proved, finite check].

**Conventions.** As in §0. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A,C,G,T}`. `F_x = S[x, x + lambda)` is a cyclic `(L-1)`-window. `k_S = k_S(h) = min(klog(h), floor(L/2))`. `H_0(h)` is the least `2^j L >= h` with `j >= 1`. `Full(H)` holds iff `L * 3307^{k(H)} * bitlen(H*L) <= 32 * H * 3136^{k(H)}` in exact integer arithmetic. `rho = 3307/3136`, `kappa = 32`. The tested end-regime family at scale `H` with `Full(H)` false is `T_{k(H)}^{D_end}(F) = {contiguous k(H)-mers of F} ∪ {E_{k(H)}(F)}` (one end pattern per window).

**Lemma B1 (band forces the end regime).** [proved] Assume `L >= 400` and `L < h < 2L` (the band). Then `H_0(h) = 2L`, `Full(2L)` is false, and `D_S = D_end = {lambda}`. Consequently at scale `H_0(h)` the tested two-block family is only the end pattern plus the contiguous `k(H_0)`-mers of `F`; the same holds at every higher scale `H` with `Full(H)` false. This is an initial interval by Proposition REG imported (once `Full` becomes true it stays true).

*Proof.* Since `L < h <= 2L - 1`, the least scale `2^j L >= h` with `j >= 1` is `2L`, so `H_0(h)=2L`. By definition of `Full` (dividing by `L`), `Full(2L)` means `rho^{k(2L)} * bitlen(2L^2) <= 64`. At `L=400` this fails because `k(800)=29`, `bitlen(320000)=19`, and `rho^{29} * 19 = 88.601... > 64` (exact rational ratio `1.384394...`). For larger `L` both factors are nondecreasing in `L` (`k(2L)=min(klog(2L),L)` is nondecreasing and `bitlen(2L^2)` is nondecreasing), so the inequality fails for every `L >= 400`. Therefore `D_S = D_end` by definition, and `D(H_0)=D_end`. For any scale `H >= H_0(h)` with `Full(H)` false, `D(H)=D_end` as well. ∎

**Witness B2 (band SHADOW obstruction, fixed instance).** [proved by explicit finite check] Fix `L = 1000`, `lambda = 999`, `h = 1600` (band: `1000 < 1600 < 2000`), and `k_S = k_S(1600) = min(klog(1600), floor(L/2)) = min(33, 500) = 33`. Let `S := A^{1098} C A^{500} C` (cyclic, length 1600; `C` at positions 1098 and 1599). Then `S` is primitive, and the window `F := S[100, 100+lambda) = A^{998} C` is a non-run `(L-1)`-window with the following properties:

1. `c(F) = 1` (its only cyclic occurrence starts at 100; the only other position with `S[y+998]=C` is `y=601`, but `S[601+497]=S[1098]=C` while `F[497]=A`).
2. The contiguous `k_S`-mers of `F` are exactly `A^{33}` with cyclic count 1534 and `A^{32}C` with cyclic count 2 (occurrences at 1066 and 1567). In particular the contiguous-`k_S`-mer minimum is 2, attained at `A^{k_S-1}C`.
3. The end pattern `E_{k_S}(F) = F|_{[0,b_1) ∪ [lambda-b_2, lambda)}` with `b_1=ceil(k_S/2)=17`, `b_2=floor(k_S/2)=16` has cyclic count 2 (occurrences at positions 100 and 601). Its last block is `F[983,999)=A^{15}C = A^{b_2-1}C` (columns 983..997 are `A`, column 998 is `C`).
4. Therefore `min_{P in T_{k_S}^{D_end}(F)} c(P) = 2 > 1 = c(F)`, and `F` has no certificate in the end-regime family.

*Proof.* (1) `F` contains `C` only at column 998. The two `C`'s of `S` are at 1098 and 1599, so `S[y+998]=C` only for `y=100` and `y=601` (mod 1600). At `y=100`, `S[100,1098)=A^{998}` and `S[1098]=C`, giving `F`. At `y=601`, `S[601+497]=S[1098]=C` but `F[497]=A`, so the window differs. (2) `F=A^{998}C` has contiguous 33-mers `A^{33}` at offsets 0..965 and `A^{32}C` at offset 966. Direct cyclic counting in `S` gives `c(A^{33})=1534` and `c(A^{32}C)=2` (anchors 1066,1567). (3) The end pattern requires `A^{17}` on columns 0..16 and `A^{15}C` on columns 983..998. At `y=100` this is the true window. At `y=601`, columns 0..16 map to `S[601..617]=A^{17}`, and columns 983..998 map to `S[1584..1598]=A^{15}` followed by `S[1599]=C`. No other anchor satisfies the right block `A^{15}C`. (4) By (1)-(3) and Lemma C2(1) (a sub-pattern has count at least the window count; conversely a certificate would need count 1), the minimum over contiguous `k_S`-mers and the end pattern is 2, while `c(F)=1`. ∎

**Corollary B3 (end-pattern two-block certificates are not complete in the band).** [proved] There exists a primitive cyclic band truth `S` at `L=1000`, `h=1600` and a non-run window `F=A^{998}C` of `S` such that no contiguous `k_S`-mer and no end pattern certifies `F`. Hence the end-regime family `T_{k_S}^{D_end}` is not a certificate family for every band truth, and `XREP-2`'s end-regime branch cannot list this window by a certificate (it may still be excluded by other means only if some other mechanism applies; this note makes no such claim).

*Proof.* Immediate from Lemma B1 (for `L=1000`, `h=1600`, `H_0=2000`, `Full(2000)` false, so the tested family is the end regime) and Witness B2. ∎

**Scope and non-claims.** [proved] This note establishes only the obstruction above. It does **not** claim:
- that B2 is outside every merged proposer row (that would require a row-by-row check against the full family and is not done here);
- that no other affordable band mechanism certifies B2 (a different proposer may list it);
- that every SHADOW-type word lies in the band obstruction class beyond the exhibited witness;
- that the fixed witness `S` is in `C_506(1000)` (not checked here);
- that the same `h=1600` witness gives the same band/end-regime obstruction for every `L>=400` (for `L!=1000` the window form/counts and the band condition change; this is not claimed);
- any lower bound for the #506 milestone-2 family, any closure of the band, or milestone-2 completion.

[judgement] The mechanism is the same as the SHADOW obstruction in two-block-certificates-506.md §7: a medium run in step shadows the end pattern. The only new point is that the band forces `D_S=D_end` at the truth scale `H_0` (and at every scale before `Full(H)` becomes true), so the full-span repair used by `XREP-2` outside the band is unavailable at those scales.

**Verifier.** `verify_506_bl_balanced_twoblock_certificates_audit.py` (standard library, `python3 -I`; it resolves this note's links from `docs/research/`) prints `OK: 10 checks passed` and exits 0 in about 25 seconds. `--mutate` replaces one claim in each block by a false variant, prints `MUTATION: 10/10 blocks caught` and exits 1. The independent audit checker confirms the repaired constants and witness facts.


## Links

[two-block-certificates-506.md](two-block-certificates-506.md): the original audit note
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): the research goal document
[two-block-certificates-506-review.md](two-block-certificates-506-review.md): the repair review
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md): the XREP-RM note
[periodic-run-counts-506.md](periodic-run-counts-506.md): periodic runs note
[long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md): XREP proposer note
[xrep-unit-free-506-review.md](xrep-unit-free-506-review.md): unit-free review
[composition3-promise-506.md](composition3-promise-506.md): C_506 and X5
[almost-constant-proposer-506.md](almost-constant-proposer-506.md): Lemma S
[tournament-composition-506.md](tournament-composition-506.md): raw completeness
## Blocks

* **[A]** Lemma C2 and Lemma MONO2 by brute force; least counts over the even-split family and their stability from `k` to `k + 1`.
* **[B]** Lemmas INH and HD against rows from scratch.
* **[C]** Proposition ANCH: the explicit word, recounted by scanning; the random census.
* **[D]** Lemma RF on planted run words: Lemma TB's difference, head flow, no true head refuted, the last `k`-mer of a passing head occurs, ISO leaves no false pass, and the three kinds of false passes.
* **[E]** Lemma FR′ (1/18 precision) and decision margins.
* **[F]** Proposition REG, first full scales, band `Full(2L)` failure.
* **[G]** Constants: XREP-RM Need reproduced; repaired XREP-2 Need (m2 family `8192HL^2`, relay per-read cost `2L^2+31VL+3L+4V`) exact range + majorant + tail; block failure `3*2^-10` and the vote.
* **[H]** Witnesses at `L=1000` (SAMECTX, SHADOW, SHADOW′, O2): class facts, certificates/refutations recounted, (R0′), (R2), dominance/meter.
* **[I]** Witness B2 and Corollary B3: band instance `S=A^1098 C A^500 C` at `L=1000`, `h=1600`, `F=A^998C`, `k_S=33`, counts `c(F)=1`, `c(A^33)=1534`, `c(A^32C)=2`, end-pattern count `2`, no certificate in the end regime.
* **[L]** Every relative link resolves from `docs/research/`.
