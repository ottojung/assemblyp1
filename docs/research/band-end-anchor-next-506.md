# Band end-anchor next step: a multi-shadow obstruction to EA certification (#506, exactly `epsilon = 1/20`)

Status: small exact note; not independently audited; not Lean-checked. 2026-12-26, written against `origin/optimal-noisy`. It uses [band-end-anchor-506.md](band-end-anchor-506.md) (EA/SA definitions, Lemma EA-select, Proposition B2-EA), [primary-regime-next-506.md](primary-regime-next-506.md) (Lemma PR1, Corollary PR2, single-shadow narrowing), [band-two-block-506.md](band-two-block-506.md) (Witness B2, band end regime), [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, Lemma MONO2), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (candidate-head / run-exit terminology) and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Every claim is labelled [proved], [numerical] or [judgement]. Links are relative to `docs/research/`.

## Question

The previous notes left one open O2 (two-block) question in the band `L < h < 2L`: can the affordable end-anchored family `EA_k` fail to certify a run-exit candidate head? [primary-regime-next-506.md](primary-regime-next-506.md) Lemma PR1 eliminated the single-right-shadow case (`c(R(U)) <= 2`). This note gives the next narrowing: a concrete primitive band word in which the unique run-exit candidate head has `c(R(U)) = 3` and the three right-end shadows collectively cover every left offset, so `EA_k` certifies none of its offsets. Thus multi-shadow end anchors are not merely possible; they can be a genuine EA obstruction. No completeness theorem and no closure claim are made.

## 0. Conventions

As in [band-end-anchor-506.md](band-end-anchor-506.md) section 0 and [primary-regime-next-506.md](primary-regime-next-506.md) section 0 [imported]. `L = 1000`, `lambda = L - 1 = 999`, band `L < h < 2L`, `H_0(h) = 2L = 2000`, `k = k(H_0) = klog(2000) = 34`, `b_1 = ceil(k/2) = 17`, `b_2 = floor(k/2) = 17`. For a `lambda`-window `U`, `EA_k(U) = { U|_{[s,s+b_1) union [lambda-b_2,lambda)} : 0 <= s <= lambda - k }`, and `R(U) = U|_{[lambda-b_2,lambda)}`. A run-exit candidate head is `U = F_{j,phi}[1,lambda) b` as in [band-end-anchor-506.md](band-end-anchor-506.md) section 0 / [two-block-certificates-506.md](two-block-certificates-506.md) (R3X). `c(Q)` is the cyclic count. The witness uses the homopolymer run class `P = A` (period 1), which is a run class for `tau = p_R(L)`.

## 1. The multi-shadow witness

**Witness BEA-OBS.** [numerical; verifier [B],[C]] Let

`S = A^{1000} C A^{300} C A^{200} C`,

so `h = 1503`, `L = 1000 < h = 1503 < 2000 = 2L` (band). `S` is primitive [finite check: verifier [B]].

The unique run-exit candidate head of the first (long) `A`-run is

`U = A^{998} C` (length `lambda = 999`),

occurring cyclically only at position `2` (the last 998 `A`s of the 1000-run followed by `C`), so `c(U) = 1` [finite check: verifier [B]].

The right anchor is `R(U) = A^{16} C` (length `b_2 = 17`). It occurs once at the end of each of the three `A`-runs, so `c(R(U)) = 3` [finite check: verifier [B]]. These three occurrences give three shadow windows, starting at positions `2`, `303` and `504`.

**Proposition BEA-OBS (multi-shadow EA obstruction).** [proved by finite exhaustive check; verifier [B],[C]] For Witness BEA-OBS, `EA_k(U)` contains no certificate: for every offset `s in {0,...,lambda-k}` (that is, all 966 offsets), the pattern `P_s(U)` occurs at least twice cyclically in `S`. Equivalently, `c(P_s(U)) >= 2` for all `s`.

*Proof idea.* Each `P_s(U)` has right block `R(U) = A^{16} C`, so any occurrence must be one of the three shadow windows (the three `A`-runs ending in `C`). The left block is `A^{17}`. For a fixed shadow window, its left block matches at offset `s` exactly when the 17 positions starting `s` places into that window are all `A`. The three windows have A-runs of lengths 1000, 300 and 200; their left-match offset sets are computed exhaustively. The exhaustive check [verifier [C]] shows that for every one of the 966 offsets, at least two of these three windows match on the left block. Since the true occurrence (window 2) is always one of them, at least one shadow contributes a second occurrence, so no offset has count 1. The counts are checked exhaustively over all windows and offsets [verifier [B],[C]].

**Corollary (narrowing).** [proved + judgement] Lemma PR1 of [primary-regime-next-506.md](primary-regime-next-506.md) showed that a single right-end shadow cannot obstruct `EA_k` for a unique head. Witness BEA-OBS shows that three shadows can: the obstruction is not excluded by the single-shadow argument. The remaining open question is therefore not whether multi-shadow covers exist (they do), but whether such a cover can occur for an XREP-2 candidate head that also satisfies the run-window / two-block existence and certificate hypotheses, and whether an alternative affordable test (or a different proposer row) handles it. This note does not answer that.

## 2. Known dead ends and scope

- **Single-shadow / two-separator dominant-run case:** eliminated by Lemma PR1 and Corollary PR2 of [primary-regime-next-506.md](primary-regime-next-506.md). Witness BEA-OBS does not contradict them; it has `c(R(U)) = 3`, not `<= 2`.
- **Fixed end pattern (`s = 0`):** already fails on B2 ([band-end-anchor-506.md](band-end-anchor-506.md), [band-two-block-506.md](band-two-block-506.md)); BEA-OBS also has no certificate at `s = 0` (count >= 2), consistent with that.
- **Start-anchored family `SA_k`:** fails on B2 ([band-end-anchor-506.md](band-end-anchor-506.md)); not re-tested here.
- **No closure claim:** this note does not prove that `EA_k` is unusable in general, does not close the band `L < h < 2L`, does not establish a lower bound, and does not claim milestone-2 completion. It exhibits one primitive band word and one candidate head for which `EA_k` gives no certificate.
- **C_506 membership:** this witness is checked here only for primitivity and the band condition. Whether it lies in `C_506(L)` (singleton own-length `L`-spectrum fibre) is not established, matching the status of Witness B2 in [band-two-block-506.md](band-two-block-506.md) section 3. The run class, candidate head and count computations are independent of that question.
- **No other noise rates:** only `epsilon = 1/20` is considered; no other rate, length regime or milestone is touched.

## 3. Verifier

[verify_506_band_end_anchor_next.py](verify_506_band_end_anchor_next.py) (standard library, `python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim per block, prints `MUTATE: FAIL`, exits 1.

Blocks:
- **[A]** Band/regime arithmetic and witness parameters (`L=1000`, `h=1503`, `k=34`, `b_1=b_2=17`).
- **[B]** Witness core: primitivity, `c(U)=1`, `c(R(U))=3`, three `R`-windows, EA certificate count 0.
- **[C]** Shadow cover: every one of the 966 offsets has at least two shadow windows matching on the left block.
- **[L]** Every relative link in this note resolves from `docs/research/`.

## Ledger

- **Question.** Does the affordable end-anchored family `EA_k` always certify a run-exit candidate head in the band `L < h < 2L`, after the single-shadow case has been eliminated?
- **Result.** No, not in general: Witness BEA-OBS (`S = A^{1000} C A^{300} C A^{200} C`, `L=1000`, `h=1503`) has a unique run-exit candidate head `U = A^{998} C` with `c(U)=1` and `c(R(U))=3`, and `EA_k(U)` has zero certificates (all 966 offsets occur at least twice). Single-shadow obstruction remains eliminated; multi-shadow covers are possible.
- **Epistemic class.** [numerical] finite exhaustive check of counts and primitivity; [proved] the logical step from "zero offsets with count 1" to "no EA certificate" (Lemma EA-select of [band-end-anchor-506.md](band-end-anchor-506.md)). [judgement] narrowing interpretation. No closure or milestone claim.
- **Assumptions.** Scope lock #506 (`epsilon=1/20`, primitive circular singleton own-length spectrum fibre, unknown `h >= L >= 2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N^*(B,L,delta)`, worst-case `O(nL)`); band `L < h < 2L`; candidate heads/run-exit form as in XREP-2/R3X; `L=1000` witness.
- **Evidence.** `python3 -I docs/research/verify_506_band_end_anchor_next.py` prints `OK`; `--mutate` prints `MUTATE: FAIL`; `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** Single-separator/two-shadow dominant-run search (Corollary PR2) found no obstruction; the obstruction requires three shadows with a collective left-offset cover.
- **Recommended next packet.** Either prove that no XREP-2 candidate head satisfying the run-window / two-block existence and certificate hypotheses can have a multi-shadow cover, or exhibit such a head and an alternative affordable test (or proposer row) handling it. Either should be a small audited note with a finite verifier.
- **Branch/commit.** `research/506-s51-bandendanchornext-20261226`.
