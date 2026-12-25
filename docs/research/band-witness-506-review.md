# Independent audit: band-witness-506.md (parameterized band XREP/end-anchor witness family; #506, exactly epsilon = 1/20)

**Date:** 2026-12-25
**Audit target:** branch `origin/research/506-s51-bandwitness-20261225` at `170ab8a985ee1a0c4d57c24766d11bce662086d1` - `docs/research/band-witness-506.md` and `docs/research/verify_506_band_witness.py`. Audited from scratch on packet branch `research/506-s51-bandwitnessaudit-20261225`, based on `origin/research/506-s51-bandwitness-20261225` with `origin/optimal-noisy` merged for merge cleanliness (merge commit `58bcba0d2`). Imports checked against the merged/audited notes: long-exact-repeat-proposer-506.md (audited, R-XR-1..7), two-block-certificates-506.md (audited, R-TBC-1..5), band-two-block-506.md (audited, R-B2B-1), band-end-anchor-506.md, and the scope lock joint-input-linear-goal-506.md.

## 0. Verdict

**PASS with repairs R-BW-1 and R-BW-2 (both applied).** The witness family and its two obstructions are correct and in scope: Definition W gives a nonempty parameterized band family `S_{L,p,q}=A^p C A^q C` (`L<h<2L`) with a unique non-run window `F=A^{L-2}C`; Proposition W2 shows no contiguous `k`-mer certificate (XREP/(KRmu) obstruction); Proposition W3 shows the end pattern `E_k(F)` is shadowed and the end-regime two-block family does not certify `F`. The verifier and its mutation check pass. No closure or milestone-2 claim is made. R-BW-1 fixes an off-by-one in the proof of Lemma W1(3). R-BW-2 narrows an overclaim in Proposition W2/W4 about membership in `H_XR`/`H_XR'` to the conditional form consistent with section 4's disclaimer that `C_506` membership is not checked.

## 1. Witness/obstruction statement correct and scoped - PASS with repairs R-BW-1, R-BW-2

Scope. The note is explicitly scoped to #506 / exactly `epsilon=1/20`, uses only imported audited definitions, does not consider other noise rates, does not change any leaf label, and does not claim lower bounds or milestone completion. In scope.

Definition W / Lemma W1. Parameters: `L>=6`, `2<=k<=floor(L/2)`, `p>=L-2`, `k<=q<=L-3-b_1(k)`, `h=p+q+2` with `L<h<2L`; `S=A^p C A^q C`; `s0=p-(L-2)`; `F=S[s0,s0+lambda)=A^{L-2}C` with `lambda=L-1`. Checked:
- `F` has length `L-1` and equals `A^{L-2}C` because `s0>=0` (from `p>=L-2`) and the first `L-2` positions land in the first `A`-run.
- `h` is in the band by the parameter condition.
- Primitivity if `p!=q`: the two `C` positions are at cyclic distances `p+1` and `q+1`; a nontrivial rotation preserving the two-`C` set would have to swap them, forcing `p=q`. Correct.
- `c(F)=1`: the two candidate anchors are `y0=s0` (giving `F`) and `y2=h-L+1`. At `y2` the window spans the first `C` at position `p` at offset `p-y2=L-3-q`, which lies in `[1, lambda-1)` by `q<=L-3-b_1(k)` and `q>=k>=2`; hence that window has an internal `C` and cannot equal `A^{L-2}C`. The candidate anchors are distinct because `y2-y0=q+1` in `(0,h)`. Correct.
- Nonempty for `L>=400`: canonical `p=L-1`, `q=k` gives `h=L+k+1` (`L+3<=h<=3L/2+1<2L`) and `k+b_1(k)<=3k/2<=3L/4<=L-3`. Correct.

R-BW-1 (low, applied). The proof of Lemma W1(3) stated `p-y2 = L-2-q >= 1+b_1(k)`. The correct value is `p-y2 = L-3-q`, and the needed inequality is `L-3-q >= b_1(k)`, which is exactly the parameter condition `q <= L-3-b_1(k)` (giving `p-y2 <= L-3 < lambda-1`). The conclusion `c(F)=1` is unchanged; only the proof text was corrected.

Proposition W2. The contiguous `k`-mers of `F=A^{L-2}C` are `A^k` (starts `0..L-2-k`) and `A^{k-1}C` (start `L-1-k`). Counts:
- `c(A^k) >= (p-k+1)+(q-k+1) >= 2` because `p>=L-2>=k` and `q>=k`.
- `c(A^{k-1}C) >= 2` from the two `C` positions, distinct because `q+1>0` mod `h`.
Thus every contiguous `k`-mer occurs at least twice while `c(F)=1`. A contiguous certificate of length at most `k` would extend inside `F` to a contiguous `k`-mer of count `c(F)` (Lemma C2(1)/(3)), contradiction. Correct.

R-BW-2 (low, applied). The original sentence "Taking `k=k_S(h)` ..., `S` is not in `H_XR(L)` and not in `H_XR'(L)`, because (KRmu) fails at `F`" overreached: `H_XR`/`H_XR'` require `S in C_506(L)`, which the note explicitly does not claim (section 4). The construction does violate (KRmu) at `F`, so any `C_506` member with these parameters could not be in `H_XR`/`H_XR'`. The wording was changed to this conditional form, and Corollary W4 was adjusted correspondingly. This does not weaken the certificate-family obstruction.

Proposition W3. `E_k(F)=F|_{[0,b_1) union [lambda-b_2,lambda)} = A^{b_1}` plus `A^{b_2-1}C`. Occurrences:
- at `y0=s0` (by construction);
- at `y2=h-L+1=p+q-L+3`, where the left block lies in the first `A`-run (`y2+b_1-1 <= p-1` by `q <= L-3-b_1`) and the right block is `A^{b_2-1}C` ending at the second `C` (`h-b_2 >= p+1` by `q >= b_2-1`, in fact `q>=k>=b_2`).
The two anchors are distinct (`y2-y0=q+1`). Hence `c(E_k(F))>=2 > 1 = c(F)`, so the end-regime family `T_k^{D_end}(F)` (k-mers of `F` plus `E_k(F)`) has minimum at least 2 and certifies nothing. Combined with W2, for `L>=400` in the band (`H_0(h)=2L`, `D(H_0)=D_end` by Lemma B1 of band-two-block-506.md, audited) this is the end-regime two-block obstruction. Correct.

Corollary W4. Canonical `S_{L,L-1,k}=A^{L-1} C A^k C` (`h=L+k+1`, `L<h<2L`) is primitive (`L-1 != k`), satisfies the parameter conditions for `L>=400` and `2<=k<=floor(L/2)`, and inherits W1--W3. The band-regime sentence is now conditional on `C_506` membership, consistent with section 4.

Section 4 non-claims. The note explicitly disclaims `C_506`/BEST membership, row-by-row coverage, exhaustion of band obstructions, lower bounds, and milestone-2 completion. No closure claim. Correct.

## 2. Verifier rerun + --mutate - PASS

Reran from scratch in this worktree on the repaired note:

- `python3 -I docs/research/verify_506_band_witness.py` -> `OK`, exit 0.
- `python3 -I docs/research/verify_506_band_witness.py --mutate` -> `MUTATION: 5/5 blocks caught`, exit 1.

Blocks:
- [A] parameter/canonical-family validity for sampled `L,k` (band, primitivity, `c(F)=1`).
- [B] contiguous `k`-mer minimum at least 2 (XREP/(KRmu) obstruction), by exact cyclic counting.
- [C] end-pattern shadow count at least 2 and `D_end` family minimum at least 2.
- [D] concrete B2-like instance (`L=1000,p=1098,q=500,k=33`) matches the arithmetic.
- [L] every relative link in the note resolves from `docs/research/`.

The verifier is stdlib-only, `python3 -I`-clean, and the mutation check flips one checked claim per block and fails all five. `scripts/check-research-docs.py` passes.

## 3. Arithmetic checked - PASS with repair R-BW-1

Independent re-derivation (above) confirms the parameter inequalities, primitivity, `c(F)=1`, the contiguous `k`-mer counts, the end-pattern occurrence positions, and the canonical/nonempty arithmetic. The only arithmetic slip was the off-by-one `p-y2 = L-2-q` in the proof of Lemma W1(3), corrected to `L-3-q` (R-BW-1). It did not affect any checked count or the verifier. The verifier's `valid()` uses `q <= L-3-b_1(k)`, consistent with the corrected inequality.

## 4. No closure/milestone-2 claim - PASS

The note states "No merged note is edited, no leaf label is changed, and milestone 2 is not claimed." Section 4 disclaims `C_506`/BEST membership, row-by-row coverage, exhaustion of obstructions, lower bounds, and milestone-2 completion. The ledger's recommended next packet is a band-safe mechanism or a `C_506`/fibre check, not a closure claim. The repairs add no closure claim.

## 5. Evidence / residual risk

- The obstruction is finite and directly checked by the verifier (sampled `L,k` and the B2-like instance); the proof is elementary cyclic counting.
- The note does not claim `S in C_506(L)` for the witness (consistent with section 4); row membership and any listing by another mechanism remain open, as stated.
- Residual (already stated by the note): a band-safe proposer using a different certificate shape may still list `S_{L,p,q}`; the note gives only an end-regime two-block obstruction. This is not a gap in the claim made.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-BW-1, R-BW-2 applied)**.
