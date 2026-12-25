# Independent audit: two-block-band-endanchor-506.md (end-anchored sufficiency partial lemma; #506, exactly epsilon = 1/20)

**Date:** 2026-12-25
**Audit target:** branch `origin/research/506-s51-twoblockband2-20261225` at `05fe532085b525ba8ee20397e41621e97010f5bf` — `docs/research/two-block-band-endanchor-506.md` and `docs/research/verify_506_two_block_band_endanchor.py`. Audited from scratch against `origin/optimal-noisy` at `6d81f576` (merged into the audit branch for merge cleanliness) and the merged/audited imports it cites: [two-block-certificates-506.md](two-block-certificates-506.md) (audited, R-TBC-1..5), [band-two-block-506.md](band-two-block-506.md) (audited, R-B2B-1), [band-end-anchor-506.md](band-end-anchor-506.md), and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**Target verifier rerun:** `python3 -I docs/research/verify_506_two_block_band_endanchor.py` -> `OK: verify_506_two_block_band_endanchor.py passed (A,B,C,D,L)`, exit 0. `python3 -I docs/research/verify_506_two_block_band_endanchor.py --mutate` -> `MUTATE: caught 5/5 blocks`, exit 1.

## 0. Verdict

**PASS with repair R-TBB2-1 (low, applied).** The partial lemma is correct and in scope: if the right block `R` of the end pattern has `c(R)=c(F)`, then `c(E_k(F))=c(F)`, so `E` (and hence `EA_k`) certifies `F`. The clean instance verifies the equality chain `c(F)=c(R)=c(E)=1`; the shadow instance (B2) verifies `c(F)=1`, `c(R)=c(E)=2`, so the hypothesis genuinely fails there, while the sliding offsets `s=481..497` certify. The verifier and its mutation check pass. No completeness, lower-bound, `C_506`-membership, row-membership, or milestone-2 claim is made. R-TBB2-1 corrects one factual slip: the clean word's `XREP` contiguous certificate has length `k_S(h=1001)=30`, so it is `A^{29}C`, not `A^{33}C`.

## 1. Statement/proof/obstruction correct and scoped — PASS with repair R-TBB2-1

*Scope.* The note is explicitly scoped to #506 / exactly `epsilon=1/20`, uses only imported definitions from the audited two-block and band notes, does not consider other noise rates, does not change any leaf label, and makes no lower-bound or milestone-completion claim. In scope.

*Lemma EA-rightblock (proved).* Let `F` be a `lambda`-window with `c(F)>=1`, `k>=2`, `b_1+b_2=k<=lambda`, `R=R_k(F)`. If `c(R)=c(F)`, then `c(E_k(F))=c(F)`. Proof: `E` is a sub-pattern of `F`, so Lemma C2(1) gives `c(E)>=c(F)`; `R` is a sub-pattern of `E`, so `c(E)<=c(R)`; under the hypothesis `c(F)<=c(E)<=c(F)`. Then Lemma C2(2) makes `E` a certificate, and `E` is the `s=0` member of `EA_k(F)`, so the family contains a certificate. The monotonicity directions are correct (`c` is nonincreasing under adding points). Correct.

*Corollary EA-rightblock-fail (proved).* If `c(R)>c(F)`, the end pattern may or may not certify `F`; the inequality `c(F)<=c(E)<=c(R)` leaves `c(E)` in `[c(F),c(R)]`. Witness B2 is the case `c(F)=1`, `c(R)=2`, `c(E)=2` (end pattern not a certificate), while the sliding offsets `s=481..497` certify. The corollary correctly states that the hypothesis is sufficient for the end pattern alone, not a completeness theorem for `EA_k`. Correct.

*Clean instance (§2.1).* `L=1000`, `H=2L=2000`, `k=k(H)=34`, `b_1=b_2=17`, `S_clean=A^{1000}C` (`h=1001`, band). `F=S_clean[2,2+999)=A^{998}C`. `c(F)=1` (single `C`, only anchor 2), `R=A^{16}C` has `c(R)=1`, and `E` has `c(E)=1` (verified by direct cyclic scan: the right block `A^{16}C` forces the anchor to 2, and the left block `A^{17}` matches there). The equality chain and certification claim hold. The only error is the side remark about `XREP`'s contiguous certificate (R-TBB2-1).

*R-TBB2-1 (low, applied).* The note said "This word is already listed by `XREP`'s contiguous certificate `A^{33}C`." But `XREP` lists using `k_S(h)=min(klog(h), floor(L/2))`, and `klog(1001)=30`, so `k_S=30` and the contiguous certificate is `A^{29}C` (29 `A`s plus the trailing `C`). `A^{33}C` would be length 34, matching `k(H)=34` at the scale `H=2L`, not `k_S`. The repair changes `A^{33}C` to `A^{29}C` (annotating `k_S(h=1001)=30`). This does not affect the lemma or the verifier (which does not check this remark).

*Shadow instance (§2.2, B2).* `L=1000`, `h=1600`, `S=A^{1098}C A^{500}C`, `F=S[100,100+999)=A^{998}C`, `k=k(2L)=34`, `b_1=b_2=17`. `c(F)=1` (the occurrence at anchor 601 fails because `S[1098]=C` lies inside the required `A^{998}`), `R=A^{16}C` occurs at both `C` positions so `c(R)=2`, and `E` has count 2 (anchors 100 and 601). Thus the hypothesis `c(R)=c(F)` fails and the end pattern does not certify. The sliding members `s=481..497` of `EA_k(F)` have count 1 and certify `F` (verified exhaustively). All counts match the verifier's direct cyclic scans. Correct.

*§2.3 / §3 (non-claims).* The note explicitly disclaims completeness of `EA_k` for band candidate heads, a right-block-only test as a complete band mechanism, any lower bound, any closure of the band, any milestone-2 completion claim, and `C_506` membership for either instance. No overclaim. Correct.

## 2. Verifier rerun + --mutate — PASS

Reran from scratch in this worktree on the repaired note:

- `python3 -I docs/research/verify_506_two_block_band_endanchor.py` -> `[A] OK [B] OK [C] OK [D] OK [L] OK` / `OK: ... passed (A,B,C,D,L)`, exit 0.
- `python3 -I docs/research/verify_506_two_block_band_endanchor.py --mutate` -> all five blocks caught (`[A]` Full(2L) mutation, `[B]` clean counts, `[C]` shadow counts and offsets, `[D]` hypothesis, `[L]` broken link), `MUTATE: caught 5/5 blocks`, exit 1.

Block A checks band membership for both words, `klog(2L)=34`, `b_1=b_2=17`, and `Full(2L)` false (exact integer form `L*3307^k*bitlen(HL) <= 32*H*3136^k`). Block B checks the clean instance counts and monotonicity `c(F)<=c(E)<=c(R)` and that the end pattern certifies. Block C checks the shadow instance counts, monotonicity, that the end pattern does not certify, and that the certifying sliding offsets are exactly `481..497`. Block D checks the hypothesis/implication on both instances. Block L checks that every relative markdown link resolves. The verifier is stdlib-only and makes no external-network assumptions. Mutation coverage is 5/5 blocks.

## 3. Arithmetic checked — PASS

- `L=1000`, `lambda=L-1=999`, `H=2L=2000`, `k=k(H)=min(klog(2000), floor(L/2))=min(34,500)=34`, `b_1=ceil(34/2)=17`, `b_2=floor(34/2)=17`, `b_1+b_2=34<=999`. Verified by recomputation (`klog(2000)=34`).
- `Full(2L)`: `L*3307^34*bitlen(2000000) = 1000*3307^34*21` vs `32*2000*3136^34 = 64000*3136^34`; since `3307/3136 = rho ≈ 1.0545` and `rho^34 ≈ 6.0`, the LHS/ratio is `21*rho^34/64 ≈ 1.96 > 1`, so `Full(2L)` is false. Verified exhaustively by the verifier for `L=400..20000` and by sampling to `10^6`.
- Clean word: `h=1001` (`1000 < 1001 < 2000`, band); `F` length 999; `c(F)=c(R)=c(E)=1`. Shadow word: `h=1600` (`1000 < 1600 < 2000`, band); `F` length 999; `c(F)=1`, `c(R)=c(E)=2`; certifying offsets `481..497` (17 offsets, spans `502..518`). All reproduced by independent cyclic scans in the verifier.
- `k_S` correction: `klog(1001)=30`, so `k_S(h=1001)=30` and the contiguous certificate is `A^{29}C`. Verified.

## 4. No closure/milestone-2 claim — PASS

The note states "not independently audited; not Lean-checked" and "No merged note is edited, no leaf label is changed, and milestone 2 is not claimed." Section 3 ("Scope and non-claims") explicitly disclaims: completeness of `EA_k` for band candidate heads; that every band truth has an unshadowed right block (B2 shows otherwise); any lower bound for the #506 milestone-2 family; any closure of the band; milestone-2 completion; and `C_506` membership for either instance. The ledger's recommended next packet is a completeness proof/refutation for the full sliding family `EA_k` or an integration into the end-anchored cost/soundness note, not a closure claim. The repair adds no closure claim.

## 5. Evidence / residual risk

- The lemma is a small exact combinatorial proof from the audited Lemma C2 (imported); the finite instances are fully checked by exhaustive cyclic scans in the verifier.
- Residual (already stated by the note): Lemma EA-rightblock is a sufficient condition for the end pattern alone. It does not show that `EA_k` is complete for band candidate heads (a head may have `c(R)>c(F)` yet some sliding `s` certifies, as in B2, or may have no sliding certificate at all). The note makes no such completeness claim, and the recommended next packet targets exactly this open question.
- Residual (already stated by the note): the hypothesis `c(R)=c(F)` is not necessary for `EA_k` completeness (B2 certifies via sliding offsets), so a right-block-only test is insufficient as a complete band mechanism.

Overall for merge into `optimal-noisy`: **PASS with repairs** — R-TBB2-1 (correct `A^{33}C` to `A^{29}C` for `k_S(h=1001)=30`) applied; lemma/proof and both finite instances verified; verifier and mutation pass (5/5 blocks); no closure or milestone-2 claim.
