# Audit: two-block cert band `L<h<2L` (#506, M2, exactly `epsilon=1/20`)

**Audit verdict: PASS (minor notes).** Independently audited the packet
`research/506-s51-twoblock-band-hlt2L-20261231` (tip `e13b570cf`,
`research: two-block cert band L<h<2L (#506 M2)`), based on
`origin/optimal-noisy` tip `733e913d05` at audit time.

**Scope lock (reproduced).** Issue #506 milestone 2 only, exactly
`epsilon=1/20` symmetric substitution: primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2` (this packet: band
`L < h < 2L`, `L >= 400`), branching allowed, `n` iid uniform-start oriented
reads of common length `L`, estimator receives neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rate, no general lower bound, no closure of the band or class,
and no milestone-2 completion claim.

## 1. What was audited

Packet files (read from commit `e13b570cf`):
- `docs/research/two-block-band-hlt2L-506.md`
- `docs/research/verify_506_two_block_band_hlt2L.py`

Packet claim (small, local): Proposition EPB gives an exact end-pattern
certificate/obstruction boundary on the explicit two-`C` band subfamily
`B2fam(L,h) = {A^p C A^q C : p+q+2=h, p>=L-2, 0<=q<=L-3}` for the fixed window
`F=A^{L-2}C` at offset `y0=p-L+2`, in the band `L<h<2L`, `L>=400`.

## 2. Checks performed

### 2.1 Packet verifier (as shipped)

Ran from a clean temp directory containing the packet note/script and the cited
reference notes:

- `python3 -I verify_506_two_block_band_hlt2L.py` -> `OK: verify_506_two_block_band_hlt2L.py passed (A,B,C,L)` (exit 0).
- `python3 -I verify_506_two_block_band_hlt2L.py --mutate` -> `MUTATE: caught 4/4 blocks` (exit 1, expected).

### 2.2 Independent audit verifier

Added `docs/research/verify_506_two_block_band_hlt2L_audit.py` (stdlib only).
It independently recomputes `klog`/`Full`/primitivity, brute-forces anchors over
**all** `h` positions (not only the two `C`-derived candidates) for the named
witnesses and for an exhaustive `B2fam(1000,h)` sweep (`h in {1200,1600,1999}`,
all admissible `q`), checks the EPB boundary equality, checks the B2
contiguous-k-mer minimum, and checks scope/non-closure wording and link targets.

- `python3 -I docs/research/verify_506_two_block_band_hlt2L_audit.py` -> `OK: verify_506_two_block_band_hlt2L_audit.py passed (A,B,C,D,L)`.
- `python3 -I docs/research/verify_506_two_block_band_hlt2L_audit.py --mutate` -> `MUTATE: caught 5/5 blocks` (exit 1, expected).

### 2.3 Manual/math spot checks

- `y0 = p-L+2`, `y2 = h-L+1` are the only solutions of `S[y+lambda-1]=C` since
  `S` has exactly two `C`'s at `p` and `h-1` and `lambda=L-1`. Verified.
- `F` at `y0` is `A^{lambda-1}C`: `y0+lambda-1=p` gives the terminal `C`, and
  `y0..p-1` has length `L-2=lambda-1` inside the initial `A^p` run because
  `p>=L-2`. Verified.
- `y2` is not an `F`-anchor: the window needs `A^{L-2}` on `[y2,h-2]`, but that
  interval hits `p` unless `q>=L-2`; `q<=L-3` rules this out. Verified.
- Primitivity: a nontrivial rotation swaps the two `C` positions iff `p=q`,
  hence `S_{p,q}` is primitive iff `p!=q`. Verified (B2/C1/C2 all have `p!=q`).
- End pattern contains `(lambda-1,C)` because `b_2=floor(k/2)>=1` for the stated
  range (`k>=klog(h)>=klog(401)>=26`). Therefore every end-pattern anchor is a
  `C`-anchor, so anchors are a subset of `{y0,y2}` and `c(E_k(F)) in {1,2}`.
  Verified.
- Right-block shadow condition at `y2`: `S[h-b2 .. h-2] = A^{b2-1}` iff
  `q >= b2-1`. Left-block shadow condition: `S[y2 .. y2+b1-1] = A^{b1}` iff
  `y2+b1-1 <= p-1` iff `q <= L-3-b1` (using `q<=L-3`). Verified algebraically.
- Witness arithmetic: B2 `(L,h,p,q,k,b1,b2,y0,y2)=(1000,1600,1098,500,33,17,16,100,601)`;
  C1 `(1000,1600,1588,10,33,17,16,590,601)`, `q=10 <= b2-2=14`; C2
  `(1000,1999,1007,990,34,17,17,9,1000)`, `q=990 >= L-2-b1=981`. Verified.
- Band/regime import: `Full(2L)` is false for `L>=400` by the cited Lemma B1 /
  Proposition REG argument in `band-two-block-506.md`; packet's finite check is
  consistent (sampled). The imported claim is cited, not reproved here.

### 2.4 Scope / non-overclaim check

The note explicitly states: no closure claim, not a milestone-2 completion
claim, no general lower bound, no other noise rate, no `C_506` membership claim
for the witnesses beyond what is stated, and `[open]` items remain open. This
matches the #506 scope lock.

## 3. Minor notes (non-blocking)

1. **Verifier block C candidate shortcut.** The packet verifier's block C
   enumerates anchors only among `{y0,y2}` (after checking the `C`-position
   reduction). This is mathematically justified, but it is less independent than
   a brute-force scan over all positions. The audit verifier brute-forces all
   `h` positions.
2. **Remark wording.** Proposition EPB remark (5) says "two occurrences of A^k"
   as a sufficient check; the intended concrete witness fact is that the end
   `k`-mer `A^{k-1}C` has count 2, while `A^k` has large count in `B2fam`. The
   proposition's stated conclusion is unaffected (it defers the contiguous-minimum
   claim to the verifier/witness rows and the verifier computes the actual
   minimum).
3. **Imported regime claim.** Lemma B1 / `D_S=D_end` is imported from
   `band-two-block-506.md` (already audited) and only sanity-checked here by the
   finite `Full` computation; this is appropriate for the packet's scope.

## 4. Verdict

**PASS.** The packet's mathematical claim is narrow, correctly scoped, and
supported by the cited imports plus finite/brute-force checks. No closure or
milestone-2 completion claim is made. The two minor notes above do not invalidate
the proposition or the witness table.

## 5. Evidence

- Packet verifier: `python3 -I docs/research/verify_506_two_block_band_hlt2L.py` -> `OK` (exit 0); `--mutate` caught 4/4.
- Audit verifier: `python3 -I docs/research/verify_506_two_block_band_hlt2L_audit.py` -> `OK` (exit 0); `--mutate` caught 5/5.
- `python3 scripts/check-research-docs.py` passes.

## 6. Ledger

- **Question.** Independently audit the `two-block-band-hlt2L-506` packet (Proposition EPB boundary on `B2fam` in band `L<h<2L`, `epsilon=1/20`).
- **Result.** PASS with minor notes. The EPB anchor reduction and boundary inequalities check out; named witnesses B2/C1/C2 and an exhaustive `B2fam(1000,h)` brute-force sweep (all positions) confirm the stated certificate/obstruction split.
- **Epistemic class.** Independent audit: [finite check] by packet verifier and audit verifier; [proved] status of EPB is supported by the note's argument (audited here); imported regime facts remain [imported, audited] from cited notes.
- **Assumptions.** Scope lock #506 milestone 2, exactly `epsilon=1/20`; `L>=400`; band `L<h<2L`; cited imported notes (`two-block-certificates-506.md`, `band-two-block-506.md`) as stated.
- **Evidence.** Commands above; audit script `docs/research/verify_506_two_block_band_hlt2L_audit.py`.
- **Failed approaches.** None (audit only; no new construction attempted).
- **Recommended next packet.** Address the two minor notes only if the packet is revised: make block C brute-force all positions (or state the candidate reduction as the reason), and tighten remark (5) to name `A^{k-1}C` as the counted end k-mer. No mathematical change needed.
- **Branch/commit.** `audit/506-s51-two-block-band-hlt2L-20261231` (this audit).
