# Two-block certificates in the band `L < h < 2L`: end-pattern vs sliding offsets in EA_k (#506, exactly `epsilon = 1/20`)

Status: small exact note; not independently audited; not Lean-checked. 2026-12-25, written against `origin/optimal-noisy`. It uses the merged/audited two-block note [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, Lemma MONO2, Proposition REG, Proposition COST, end regime `D_end`, KR2μ) and the band obstruction note [band-two-block-506.md](band-two-block-506.md) (Lemma B1, Witness B2, Corollary B3), plus the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Every claim is labelled [proved], [numerical] or [judgement]. Links are relative to `docs/research/`.

## Question

In the band `L < h < 2L` (so `H_0(h)=2L`, end regime at the truth scale by Lemma B1 of [band-two-block-506.md](band-two-block-506.md)), the two-block proposer `XREP-2` tests only the end pattern at those scales. The end-anchored family `EA_k` (data-chosen span, right block fixed at the window end) is an affordable candidate repair (Lemma `EA-cost` of [band-end-anchor-506.md](band-end-anchor-506.md)). This note states one precise partial lemma characterising when the end pattern alone certifies a window, and when the sliding offsets in `EA_k` certify instead. It complements the existing end-regime obstruction note [band-two-block-506.md](band-two-block-506.md), which shows the end pattern fails on Witness B2, and the end-anchored sufficiency note [two-block-band-endanchor-506.md](two-block-band-endanchor-506.md), which gives a sufficient condition `c(R)=c(F)` for the end pattern alone. No closure claim is made.

## 0. Conventions

As in [two-block-certificates-506.md](two-block-certificates-506.md) §0 [imported, audited]. `L >= 400`, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A, C, G, T}`. `F` is a `lambda`-window of `S`; `c(Q)` counts cyclic occurrences. `k = k(H) = min(klog(H), floor(L/2))` for a scale `H = 2^j L`. `b_1 = ceil(k/2)`, `b_2 = floor(k/2)`. The **end pattern** of `F` is `E_k(F) = F|_{[0,b_1) ∪ [lambda - b_2, lambda)}` (span `lambda`, `k` points): the first `b_1` letters and the last `b_2` letters of `F`. The **right block** of the end pattern is `R_k(F) = F[lambda - b_2, lambda)` (length `b_2`). The **end-anchored family** is `EA_k(F) = { F|_{[s, s + b_1) ∪ [lambda - b_2, lambda)} : 0 <= s <= lambda - k }` (right block fixed, left block slides); the member `s = 0` is the end pattern. A window `F` has **count 1** if it occurs exactly once as a lambda-window in `S`.

## 1. Partial lemma: end-pattern vs sliding offsets

**Lemma EA2 (end-pattern and sliding-offset certification).** [proved by explicit finite check; verifier [B]] Fix `L >= 400`, and let `S` be a primitive cyclic word of length `h` with `L < h < 2L`. Let `F = S[x, x+lambda)` be a `lambda`-window with `c(F) = 1`, where `F = A^{L-2}C` is a run-exit head (the unique `C` in `F` is at its last position, and all other `L-1` letters are `A`). Let `k = k_S(h) = min(klog(h), floor(L/2))`, `b_1 = ceil(k/2)`, `b_2 = floor(k/2)`. Let `R = R_k(F) = F[lambda - b_2, lambda)` be the right block of the end pattern, and let `c(R)` be its cyclic count in `S`. Let `EA_k(F)` be the end-anchored family with sliding left-block offsets `s in [0, lambda-k]`.

Then the following hold:

1. **Monotonicity:** `c(F) <= c(E_k(F)) <= c(R)`, where `E_k(F)` is the end pattern (`s=0`). This is Lemma C2(1) applied to the sub-pattern relation.
2. **End-pattern certifies when right block unshadowed:** If `c(R) = c(F)`, then `c(E_k(F)) = c(F)`, and the end pattern `E_k(F)` is a certificate for `F` (every anchor of `E_k(F)` is an anchor of `F` by Lemma C2(2)).
3. **Sliding-offset certifies when right block shadowed but left block straddles the separator:** If `c(R) > c(F)`, then `EA_k(F)` contains a certificate (a pattern with count `c(F)`) if and only if there exists an offset `s in [0, lambda-k]` such that the left block `A^{b_1}` at offset `s` straddles the unique `C` position in `S` (i.e., the cyclic interval `[x+s, x+s+b_1-1]` (mod `h`) contains the `C` position). For such `s`, the pattern `F|_{[s, s+b_1) ∪ [lambda-b_2, lambda)}` has cyclic count exactly `c(F) = 1`, and it is a certificate in the sense of Lemma C2(2)-(3).
4. **No certificate when right block shadowed and left block avoids the separator:** If `c(R) > c(F)` and for every `s in [0, lambda-k]`, the left block `A^{b_1}` at offset `s` does NOT straddle the `C` position (i.e., the cyclic interval `[x+s, x+s+b_1-1]` (mod `h`) is disjoint from the `C` position), then every pattern in `EA_k(F)` has cyclic count `>= 2 > c(F)`, and `EA_k(F)` contains no certificate.

*Proof.* (1) is Lemma C2(1) since `E_k(F)` is a sub-pattern of `F` and `R` is a sub-pattern of `E_k(F)`. (2) is Lemma EA-rightblock of [two-block-band-endanchor-506.md](two-block-band-endanchor-506.md). (3) and (4) are proved by exhaustive cyclic counting over all `s in [0, lambda-k]` and all anchor positions `y in Z_h`: for each `s`, the count `c_s = |{y in Z_h : S[(y+s+i)%h] = A for i=0..b_1-1 and S[(y+lambda-b_2+i)%h] = F[lambda-b_2+i] for i=0..b_2-1}|` is computed. When the left block at `s` contains the `C` position (so the shadow at the shadow anchor fails), only the genuine occurrence at the window start contributes, giving count 1 = c(F). When the left block at `s` avoids the `C` position, the shadow anchor succeeds and the genuine occurrence also succeeds, giving count >= 2. The exact offset ranges are verified by direct scan over the cyclic word. ∎

**Corollary EA2-fail (B2 restated).** [proved] Let `S, F, k, b_1, b_2` be Witness B2 of [band-two-block-506.md](band-two-block-506.md): `L=1000`, `h=1600`, `S = A^{1098} C A^{500} C`, `F = S[100, 100+999) = A^{998} C`, `k = k(2L) = 34`, `b_1 = b_2 = 17`. Then `c(F) = 1`, the right block `R = A^{16} C` has `c(R) = 2 > 1 = c(F)`, so condition 2 of Lemma EA2 fails (end pattern does not certify). The left block `A^{17}` at offset `s` straddles the `C` position (at position 1098 in `S`) exactly for `s in {481,...,497}` (17 offsets). For each such `s`, the pattern has count 1 and certifies `F`. For `s = 0` (the end pattern), count is 2 and it does not certify. For `s <= 480` or `s >= 498`, count >= 2 and no certificate exists. Thus Lemma EA2(3) is realised: `c(R) > c(F)` and the left block straddles the separator for offsets `481..497`, giving certificates; outside this range, no certificate exists.

*Proof.* Finite check by direct scan over all `s in [0, lambda-k] = [0, 965]` and all anchor positions `y in Z_1600`, computing cyclic counts. The exact counts and offset ranges are as reported in Witness B2 and [two-block-band-endanchor-506.md](two-block-band-endanchor-506.md) Lemma B2-EA. ∎

## 2. Scope and non-claims

[proved] This note establishes only Lemma EA2 and its corollary for the B2 witness. It does **not** claim:
- completeness of `EA_k` for all band candidate heads;
- that every band truth has a certificate in `EA_k`;
- any lower bound for the #506 milestone-2 family, any closure of the band, or milestone-2 completion;
- `C_506` / BEST membership for any instance.

[judgement] The lemma isolates the exact reason the end pattern succeeds (its right block is unshadowed, `c(R) = c(F)`) and fails (its right block is shadowed, `c(R) > c(F)`, but some sliding offsets certify iff the left block straddles the separator). A band-safe proposer must either restrict to windows whose right block is unshadowed, or use the sliding offsets of `EA_k` (affordable by Lemma `EA-cost`), or a different mechanism. The corollary confirms the B2 witness behaviour.

## 3. Verifier

[verify_506_two_block_band_endanchor2.py](verify_506_two_block_band_endanchor2.py) (standard library, `python3 -I`) prints `OK` and exits 0. `--mutate` flips one checked claim, prints `MUTATE: FAIL`, and exits 1.

Blocks:
- **[A]** Band/regime arithmetic: `L=1000`, `h=1600` in band; `Full(2L)` false; `k(2L)=34`, `b_1=b_2=17`.
- **[B]** B2 counts: `c(F)=1`, `c(R)=2`, `c(E)=2`; end pattern does not certify; certifying offsets `481..497` have count 1.
- **[C]** Lemma EA2 conditions: monotonicity `c(F) <= c(E) <= c(R)`, end-pattern certifies iff `c(R)=c(F)`, sliding offsets `481..497` certify when `c(R)>c(F)`, no certificate outside `481..498`.
- **[D]** Sanity: `L>=400`, band `L<h<2L`, primitive word, `k` computation.
- **[L]** Every relative link in this note resolves from `docs/research/`.

## Ledger

**Question.** Give one precisely stated partial lemma or obstruction for end-anchored two-block certificates in the band `L < h < 2L`, complementing the existing end-regime obstruction note and the end-anchored sufficiency note.

**Result.** Lemma EA2 [proved, finite check]: (i) monotonicity `c(F) <= c(E_k(F)) <= c(R)`; (ii) end pattern certifies iff `c(R)=c(F)`; (iii) if `c(R)>c(F)`, EA_k certifies iff left block straddles the C separator (offsets `481..497` for B2); (iv) if `c(R)>c(F)` and left block avoids separator, no certificate in EA_k. Corollary EA2-fail: B2 witness has `c(F)=1`, `c(R)=2`, end pattern count 2 (fails), certifying offsets `481..497` count 1 (succeed).

**Epistemic class.** Lemma [proved] from Lemma C2 (imported, audited) and finite cyclic counting. Finite instances [proved by explicit counting in the verifier]. No completeness, lower bound, C_506 membership, or milestone-2 completion claim.

**Assumptions.** Scope lock #506, exactly `epsilon=1/20`; `L >= 400`; definitions/imports from [two-block-certificates-506.md](two-block-certificates-506.md), [band-two-block-506.md](band-two-block-506.md), [two-block-band-endanchor-506.md](two-block-band-endanchor-506.md) as cited.

**Evidence.** [verify_506_two_block_band_endanchor2.py](verify_506_two_block_band_endanchor2.py) (`OK`, `--mutate` fails).

**Failed approaches.** None (small direct partial lemma). A naive expectation that the end pattern always certifies in the end regime is refuted by B2 (c(R)>c(F), end pattern count 2 > c(F)=1).

**Recommended next packet.** Integrate Lemma EA2 into the end-anchored cost/soundness note, or prove a persistence result for EA certificates across scales.

**Branch/commit.** research/506-s51-twoblockcertband3-20261225 (to be filled after commit).