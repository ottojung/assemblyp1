# Band witness family for XREP / end-pattern routes (`L < h < 2L`, exactly `epsilon = 1/20`)

Status: small exact obstruction note; not audited; not Lean-checked. 2026-12-25, written against `origin/optimal-noisy` at `2de2a1324` (this branch is based on it). It uses the merged/audited definitions and imports of [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) (XREP, condition (KRmu), Lemma XR1; audited PASS R-XR-1..R-XR-7), [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, end regime / D_end, XREP-2; audited PASS R-TBC-1..R-TBC-5), and the band regime fact from [band-two-block-506.md](band-two-block-506.md) (Lemma B1, audited PASS R-B2B-1). No merged note is edited, no leaf label is changed, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim is labelled [proved] or [numerical]. Links are relative to `docs/research/`.

## Question

Give one explicit parameterized witness family in the band `L < h < 2L` showing why simple XREP contiguous-certificate, two-block end-pattern, and fixed-end-anchor routes fail at exact parameters. No closure claim.

## 0. Conventions

As in [two-block-certificates-506.md](two-block-certificates-506.md) §0 [imported, audited]. `L >= 400` unless said otherwise, `lambda = L - 1`. `S` is a primitive cyclic word of length `h > L` over `{A, C, G, T}`. `F_x = S[x, x + lambda)` is a cyclic `(L-1)`-window. `c(Q)` counts cyclic occurrences. `k_S(h) = min(klog(h), floor(L/2))`. For a block length `k`, `b_1(k) = ceil(k/2)`, `b_2(k) = floor(k/2)`. The end pattern of a window `F` is `E_k(F) = F|_{[0,b_1) union [lambda-b_2, lambda)}` (span `lambda`, `k` letters). "End-anchor route" here means a certificate test that anchors a fixed-size pattern to the window ends in this way (the `D_end` family of the two-block note: one block at offset 0, the other flush with the right end). This is the two-block note's end regime; it does not refer to the h=L singleton-letter anchor decoders of the x10 notes.

## 1. Parameterized band family

**Definition W (band shadow family).** [proved by direct calculation below] Fix integers `L,k,p,q` with
- `L >= 6`, `2 <= k <= floor(L/2)`;
- `p >= L-2` and `k <= q <= L-3 - b_1(k)`;
- `h := p+q+2` satisfies `L < h < 2L`.

Define `S_{L,p,q} := A^p C A^q C` (cyclic, length `h`), and let `s0 := p-(L-2)`, `F := S_{L,p,q}[s0, s0+lambda) = A^{L-2}C`.

The family is nonempty for every `L >= 400` and every `2 <= k <= floor(L/2)`: the canonical choice `q=k`, `p=L-1` gives `h=L+1+k`, which lies in the band (`L+3 <= h <= 3L/2+1 < 2L`), and satisfies `p=L-1 >= L-2` and `k <= q <= L-3-b_1(k)` because `k+b_1(k) <= 3k/2 <= 3L/4 <= L-3`.

**Lemma W1 (band, primitivity, unique window).** [proved] For `S=S_{L,p,q}` and `F` as above:
1. `S` has length `h` in the band `L < h < 2L`.
2. `S` is primitive if `p != q` (in particular the canonical choice is primitive for `L>=400`, since `p=L-1 != k=q`).
3. `c(F)=1`, and the unique occurrence is at `s0`.

*Proof.* (1) is the parameter condition. (2) The two `C` positions are `p` and `h-1`, at cyclic distances `p+1` and `q+1`. If `p!=q`, no nontrivial rotation preserves these two unequal A-run lengths, so `S` is primitive. (If `p=q`, the word is `(A^p C)^2`, non-primitive.) (3) `F` ends with `C` at offset `lambda-1=L-2`. The only C positions of `S` are `p` and `h-1`, so candidates are `y0=p-(L-2)=s0` and `y2=h-1-(L-2)=h-L+1=p+q-L+3`. At `y0`, `S[y0,y0+L-2)=A^{L-2}`, so `S[y0,y0+lambda)=F`. At `y2`, we have `p-y2 = L-3-q >= b_1(k) >= 1` (from `q <= L-3-b_1(k)`), and `p-y2 <= L-3 < lambda-1`, so `S[y2 + (p-y2)] = S[p] = C` while `F[p-y2]=A`; therefore the window at `y2` differs from `F`. Thus `c(F)=1`. ∎

## 2. Obstruction to XREP contiguous certificates

**Proposition W2 (no contiguous k-certificate; XREP (KRmu) fails).** [proved] Let `S,F,k` be as in Definition W. Then every contiguous `k`-mer of `F` has cyclic count at least `2` in `S`, while `c(F)=1`. In particular `F` has no contiguous certificate of length at most `k` in the sense of XREP Lemma XR1 / condition (KRmu). Taking `k = k_S(h)` (for `L >= 400` the canonical choice `p = L-1`, `q = k_S(h)` satisfies the parameter conditions, so such an instance exists), the construction violates (KRmu) at `F`: `F` has no contiguous certificate of length at most `k_S(h)`. Thus, if such an `S` were in `C_506(L)`, it could not be in `H_{XR}(L)` or `H_{XR'}(L)`; `C_506` membership is not claimed here (§4).

*Proof.* The contiguous `k`-mers of `F=A^{L-2}C` are `A^k` and `A^{k-1}C` (the latter occurs when the window reaches the final `C`; all others are `A^k` since `k <= L-2`). The string `A^k` occurs in the first A-run `A^p` because `p>=L-2>=k` (at least `p-k+1>=1` positions), and also in the second A-run `A^q` because `q>=k`; hence `c(A^k) >= (p-k+1) + (q-k+1) >= 2`. The string `A^{k-1}C` occurs at the first C (starting at `p-(k-1)`, valid since `p>=k-1`) and at the second C (starting at `h-1-(k-1)=p+q+2-k`, valid since `q>=k-1`); these are distinct positions, hence `c(A^{k-1}C) >= 2`. Therefore `min{c(Q): Q a contiguous k-mer of F} >= 2 > 1 = c(F)`. A contiguous certificate `Q` of length at most `k` with `c(Q)=c(F)` would extend inside `F` (since `k <= L-2 < |F|`) to a contiguous `k`-mer of count at most `c(Q)=c(F)` (Lemma C2(1) [imported, audited]), contradicting the exhibited minimum. This violates (KRmu) for this window. ∎

## 3. Obstruction to end-pattern / fixed-end-anchor routes

**Proposition W3 (end pattern shadows F).** [proved] Let `S,F,k` be as in Definition W, with `b_1=b_1(k), b_2=b_2(k)`. Then the end pattern `E_k(F)=F|_{[0,b_1) union [lambda-b_2,lambda)}` has `c(E_k(F)) >= 2 > 1 = c(F)`. Consequently the end-regime two-block family `T_k^{D_{end}}(F)={k-mers of F} union {E_k(F)}` has minimum count at least `2` and does not certify `F`.

*Proof.* `E_k(F)` requires `A^{b_1}` at offsets `0..b_1-1` and `A^{b_2-1}C` at offsets `lambda-b_2 .. lambda-1`. It occurs at `y0=s0` because `F` realizes it. It also occurs at `y2=h-L+1=p+q-L+3`. Check the left block: `y2+b_1-1 = p+q-L+2+b_1 <= p-1` by `q <= L-3-b_1`, and `y2 >= p+q-L+3 >= p+k-L+3 >= p+6-L >= 0` for `L>=6`; thus `S[y2, y2+b_1) = A^{b_1}`. Check the right block: `y2+lambda-1=h-1` is a C, and `y2+lambda-b_2 = h-b_2 >= p+1` by `q>=b_2-1`, while `h-2` is the end of the second A-run; thus `S[y2+lambda-b_2, y2+lambda-1)=A^{b_2-1}` and `S[y2+lambda-1]=C`. The two positions differ (`y2-y0=q+1 != 0`), so `c(E_k(F))>=2`. The last claim combines this with Proposition W2 and Lemma C2(4) [imported, audited]. ∎

**Corollary W4 (band XREP/end-anchor obstruction, explicit).** [proved] For every `L>=400` and every integer `k` with `2<=k<=floor(L/2)`, the canonical band witness `S_{L,L-1,k}=A^{L-1} C A^k C` (`h=L+1+k`, `L<h<2L`) is primitive and has a non-run window `F=A^{L-2}C` with `c(F)=1` but
- no contiguous `k`-mer certificate (XREP/KRmu obstruction);
- no end-pattern certificate `E_k(F)` (end-anchor / `D_end` obstruction).

Moreover, in the #506 band regime `H_0(h)=2L` and `D(H_0)=D_end` for `L>=400` [imported: band-two-block-506.md Lemma B1, audited], so at the truth scale this is exactly the two-block end-regime obstruction: the XREP contiguous-certificate condition fails by W2 (for any `C_506` member with these parameters) and the only two-block span allowed in end regime is the end anchor, which fails by W3.

*Proof.* Instantiate Definition W with `p=L-1,q=k` and apply Lemma W1 and Propositions W2--W3. The final sentence is Lemma B1 [imported, audited] plus the definitions of KRmu and `D_end`. ∎

## 4. Scope and non-claims

[proved] This note establishes only the explicit family obstruction above. It does **not** claim:
- that `S_{L,p,q}` lies in `C_{506}(L)` (singleton fibre / BEST membership is not checked here);
- that no other merged proposer lists this truth;
- that the family exhausts all band obstructions to XREP/two-block/end-anchor routes;
- any lower bound for the #506 milestone-2 family, any closure of the band, or milestone-2 completion.

[judgement] The mechanism is the same local shadow as band-two-block-506 Witness B2, made explicit as a parameterized family and stated against the XREP contiguous-certificate condition as well as the end-anchor/end-pattern family. The obstruction is local (a long A-run broken by C, with a second C-run creating a shadow end anchor); it does not rule out a band-safe proposer using a different certificate shape.

## 5. Verifier

[verify_506_band_witness.py](verify_506_band_witness.py) (standard library, `python3 -I`) prints `OK` and exits 0. `--mutate` replaces one checked claim by a false variant, prints `MUTATE: FAIL` diagnostics, and exits 1.

Blocks:
- **[A]** Parameter/canonical-family validity for sampled `L,k` (band, primitivity, `c(F)=1`).
- **[B]** Contiguous `k`-mer minimum at least `2` (XREP/KRmu obstruction), by exact cyclic counting.
- **[C]** End-pattern shadow count at least `2` and `D_end` family minimum at least `2`.
- **[D]** A concrete B2-like instance is in the family and matches the arithmetic.
- **[L]** Every relative link in this note resolves from `docs/research/`.

## Ledger

**Question.** Give an explicit parameterized witness family for a band case `L < h < 2L` showing why simple XREP/two-block/end-anchor routes fail, with exact parameters.

**Result.** Definition W gives the family `S_{L,p,q}=A^p C A^q C` (`L<h<2L`, `p>=L-2`, `k<=q<=L-3-b_1(k)`) with window `F=A^{L-2}C`, `c(F)=1` (Lemma W1). Proposition W2 shows every contiguous `k`-mer of `F` occurs at least twice, so XREP's contiguous-certificate condition (KRmu) fails at `F`. Proposition W3 shows the end pattern `E_k(F)` occurs at least twice, so the fixed-end-anchor / `D_end` two-block route fails. Corollary W4 instantiates the canonical witness `A^{L-1}C A^k C` for every `L>=400`, `2<=k<=floor(L/2)` and notes the band end-regime consequence.

**Epistemic class.** [proved] by direct cyclic counting/containment arguments; verifier confirms sampled instances and exact finite checks. No C_506 membership claim, no row-membership claim, no lower bound, no closure.

**Assumptions.** Scope lock #506, exactly `epsilon=1/20`; band `L < h < 2L`; definitions/imports cited above.

**Evidence.** [verify_506_band_witness.py](verify_506_band_witness.py) (`OK`, `--mutate` fails); cited audited notes.

**Failed approaches.** Not a failed construction packet; the constructed family is an obstruction witness. A naive choice `q>=L-2` would make the whole window non-unique (`c(F)=2`), so the parameter condition `q<=L-3-b_1(k)` is the exact middle-shadow condition.

**Recommended next packet.** A band-safe mechanism that avoids fixed-end anchors on this family (e.g. a data-chosen span / run-exit anchor or a different proposer row that lists `S_{L,p,q}`), audited separately; or a C_506/fibre check for a canonical instance to place it relative to existing rows.
