# Audit: h=L spread near-periodic FFT all-lag witness (#506, milestone 2)

## Scope
Independent audit of
`docs/research/spread-nearperiodic-fft-alllag-506.md`
and its original verifier
`docs/research/verify_506_spread_nearperiodic_fft_alllag.py`,
as committed in `39a61c430` (source worktree `blbalanced_spread_fft2_506`), session 51,
2026-12-30.

Scope lock (unchanged): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre, unknown `h >= L >= 2`; branching allowed; common
read length `L`; `n` iid uniform-start oriented reads; estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`,
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`. No other noise
rate, no general lower bound, no milestone completion claim.

## Verdict
**PASS (defensible as a bounded finite-witness / computation-route note; no M2 closure).**

The note's core claims are defensible: the FFT circular-autocorrelation identity
is algebraically correct, the O(L log L) per-read arithmetic cost is standard
(Cooley-Tukey / Bluestein), the direct-vs-FFT integer identity is checked on the
tested instances, the two-defect unique-lag profile/separation facts are
correct, and the ALLLAG pass/fail witness is a finite exact check on the stated
deterministic sample. The note explicitly disclaims M2 closure, finite-sample
concentration, extension beyond the two-defect family, and any O(L) all-lag
route.

## Findings

### F1 (defensible): FFT circular-autocorrelation identity
The note's identity `N_v(d)=sum_{j in Z_L} v_j v_{j+d} = (IFFT(|V_k|^2))_d` with
the stated unscaled DFT convention is correct. Independent check:
`|V_k|^2 = sum_{j,m} v_j v_m omega^{-(j-m)k}` and inverse DFT gives
`sum_m v_{m+d} v_m = N_v(d)`. The original verifier confirms exact integer
agreement between rounded FFT output and direct O(L^2) autocorrelation on
power-of-two and non-power-of-two lengths (including 3,5,7,11,17,31,65,127,128)
and structured cases. The float-FFT rounding is an implementation check, not
claimed as a general exact-arithmetic theorem for all L.

### F2 (defensible): channel/chi constants and affine identity
`p_bg=1/20`, `p_def=59/60`, `A=57/56`, `B=-3/56`, `s0=171/3136`,
`s1=3195/3136`, `E[chi|bg]=0`, `E[chi|def]=1` match the audited
spread-nearperiodic-correlation setup (epsilon=1/20 symmetric substitution,
DNA alphabet size 4). The affine identity
`X_d = L*B^2 + 2*(A-B)*B*Z + (A-B)^2*N_mark(d)` is algebraically correct and is
rechecked by the original verifier.

### F3 (defensible): two-defect unique-lag profile and separation
For odd `L>=5`, `P_{L,d0}={0,d0}`, `d0 in {1,...,(L-1)/2}`, the lag profile is
`c(d0)=c(L-d0)=1` and `0` otherwise (since `2*d0 != 0 mod L` for odd `L`).
Distinct members have separation exactly 1. This matches the ALLLAG-hL family
(correlation-note/all-lag-hL Lemma C1/Corollary 2a lineage) and is finite-checked.

### F4 (defensible): ALLLAG pass/fail witness semantics
The note uses the ALLLAG-hL certificate condition (err < gamma/2 and sep >= gamma)
faithfully: PASS implies `P` is the unique minimizer of `err(*)` over the finite
admitted class (Lemma 2 of all-lag-hL-506.md). The witness is finite and
deterministic: true candidate passes, wrong candidate fails on the same sample,
null profile fails, and exact-borderline error `gamma/2` fails (strict
inequality). The sample generator is explicitly labeled as a concrete finite
witness, not a channel/concentration proof.

### F5 (minor, non-blocking): cost wording
The budget-status sentence gives `n=Theta(L log L)` as an illustrative example;
the actual obstruction is per-read: FFT/all-lag computation is `O(L log L)` per
read, a `log L` factor above the `O(L)` per-read implication of the `O(nL)`
total budget (for any n>=1). The note's conclusion (over-budget, no M2 closure)
is correct. The verifier's cost check is illustrative arithmetic only.

### F6 (minor, dependency): unaudited dependency
The note imports Lemma 2 / the certificate condition from
`spread-alllag-hL-506.md` (marked not audited) and builds on other not-audited
spread notes. This audit checks the condition's stated form and the finite
witness directly; it does not audit the upstream notes.

### F7 (verifier limitation, non-blocking): mutation strength
The original verifier's `--mutate` mode flips one hardcoded assertion (wrong
candidate forced to PASS) and exits 1. This satisfies the exit-code contract but
is a weak single-mutation harness. The independent audit verifier below adds
semantic mutations covering identity, separation, boundary, and cost claims.

## Evidence (this audit)
- Original verifier: `python3 -I docs/research/verify_506_spread_nearperiodic_fft_alllag.py` -> PASS.
- Original mutate: `python3 -I docs/research/verify_506_spread_nearperiodic_fft_alllag.py --mutate` -> exit 1.
- Audit verifier: `python3 -I docs/research/verify_506_spread_nearperiodic_fft_alllag_audit.py` -> PASS.
- Audit mutate: `python3 -I docs/research/verify_506_spread_nearperiodic_fft_alllag_audit.py --mutate` -> exit 1 (all mutations caught).
- `python3 scripts/check-research-docs.py` -> PASS.

## Failed approaches / non-conclusions
- No O(L)-per-read all-lag computation or certificate is established.
- No finite-sample concentration under the #506 read budget is proved.
- No extension beyond the two-defect unique-lag finite witness.
- No M2 closure claim.

## Epistemic class
`[proved]` for the FFT identity/algebraic checks and finite pass/fail witness on
the stated deterministic sample. `[proved arithmetic]`/standard for the
`O(L log L)` computation-cost claim. `[open]` for O(L) all-lag computation,
concentration under #506 budget, larger families, and M2 closure.
