# Audit: BL-balanced spread near-periodic FFT certificate note (506, M2)

Status: independent audit note. 2026-12-30.
Audited packet: commit `5b63cfd4e` (`research/506-s51-bl-balanced-spread-fft-cert-20261230`)
file `docs/research/bl-balanced-spread-nearperiodic-fftcert-506.md` and
verifier `docs/research/verify_506_bl_balanced_spread_nearperiodic_fftcert.py`.
Scope lock: exactly `epsilon=1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`.
No M2 closure is claimed or implied.

## Verdict

**PASS with repairs (R1-R2).** The packet's core mathematical claims are
defensible for the stated exact A=3 family: Lemma A1 profile is correct,
Lemma B1 affine reduction is correct, the FFT/autocorrelation identity is
correct, and the O(L log L) vs O(nL) budget-gap obstruction is correctly
stated. The packet does not overclaim M2 closure, a finite-sample uniform
certificate, or a lower bound. Two repairs were applied to the packet text.

## Checked claims

1. **Lemma A1 (three-spike profile).** [proved, rechecked]
   For `L=3m`, `P={0,m,2m}`, differences mod `3m` are exactly `0,m,2m`,
   so `c_P(0)=c_P(m)=c_P(2m)=3` and `c_P(d)=0` otherwise. Independent
   difference-count check agrees on `m in {3,4,5,7,11,37,101}`.

2. **Lemma B1 (affine reduction).** [proved, rechecked]
   With `chi_j=B+(A-B)z_j`, cyclicity gives
   `X_d = L B^2 + 2(A-B)B Z + (A-B)^2 N(d)`, `N(d)=sum_j z_j z_{j+d}`.
   Exhaustive binary vectors `L<=8` and sampled larger vectors match exactly.

3. **E[X_d|R]=c_P(d) for d!=0.** [proved, rechecked]
   `E[chi_j|R]=[S_{R+j}!=a]` and independence of distinct read positions
   give `E[X_d|R]=c_P(d)` for `d!=0`. For `d==0`,
   `E[X_0|R]=sum_j E[chi_j^2|R]=(L-A_P)s0+A_P*s1`, which is not `c_P(0)`
   (e.g. `L=9,A_P=3` gives `10611/3136 != 3`).

4. **Lemma B2 (FFT identity / computation).** [proved identity; standard
   runtime accounting]
   For real `z`, `w(j)=z(-j)` gives `(w*z)(d)=N(d)` and
   `DFT(N)(k)=|DFT(z)(k)|^2`, hence `N=IDFT(|DFT(z)|^2)`. The identity is
   exact and was checked exhaustively for `L<=8` and on sampled family
   instances. The `O(L log L)` operation-count claim is standard FFT
   accounting (real/complex FFT with sufficient precision, or integer/NTT
   accounting) but is not a bit-level word-RAM proof here; the packet's
   hedge is adequate and the conclusion only needs "non-quadratic but above
   O(L)".

5. **Proposition C1 (budget gap).** [proved arithmetic]
   `L < L log2 L < L^2` for relevant `L`, so FFT beats direct `Theta(L^2)`
   but is a `Theta(log L)` factor over the required `O(L)` per-read / `O(nL)`
   total budget. This is an operation-count obstruction to this route, not
   a general word-RAM lower bound.

6. **Proposition C2 / non-closure.** [defensible obstruction statement]
   The packet correctly separates computation of the full statistic vector
   from a finite-sample uniform certificate: concentration, a uniform
   threshold/selection rule over all `B>=L`, `0<delta<=1/8`, and
   word-RAM-realizable bounded precision are not supplied. No M2 closure.

## Repairs applied

- **R1 (math/wording accuracy):** fixed the certificate-candidate block to
  state unbiasedness for `d!=0` only. The original text claimed the averaged
  FFT profile was an unbiased estimator of the same profile including
  `d=0`; but `E[X_0|R]=(L-3)s0+3*s1 != c_P(0)=3`. Reworded to
  "nonzero-lag defect profile" and added the explicit `d=0` mean.
- **R2 (proof clarity):** made the B2 convolution identity explicit via
  `w(j)=z(-j)`, `(w*z)(d)=N(d)`, `DFT(w)=conj(DFT(z))`, avoiding the
  ambiguous `z *~ rev(z)` notation. Also removed stray `$` and named the
  vector as "chi statistic vector" rather than "chi profile" where `d=0`
  is included.

## Residual caveats (not overclaimed)

- No finite-sample concentration/threshold for the averaged nonzero-lag
  profile is proved.
- No uniform all-`B>=L`, all-`delta` certificate is proved.
- No `O(L)`-per-read all-lag certificate is exhibited.
- No word-RAM lower bound is proved; C1 is a route-budget gap.
- The verifier checks the identity/finite instances; it is not a proof of the
  FFT runtime model.

## Evidence

- `python3 -I docs/research/verify_506_bl_balanced_spread_nearperiodic_fftcert.py`
- `python3 -I docs/research/verify_506_bl_balanced_spread_nearperiodic_fftcert.py --mutate` (fails)
- `python3 -I docs/research/verify_506_bl_balanced_spread_nearperiodic_fftcert_audit.py`
- `python3 -I docs/research/verify_506_bl_balanced_spread_nearperiodic_fftcert_audit.py --mutate` (fails)
- `python3 scripts/check-research-docs.py`
