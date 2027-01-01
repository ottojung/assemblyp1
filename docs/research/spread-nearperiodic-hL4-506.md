# h=L spread near-periodic: O(L log L) all-lag evaluator boundary in the small-defect regime (#506, M2)

Status: research note; not audited; not Lean-checked. 2026-12-31, written
against `origin/optimal-noisy` at `12713e71c` (detached worktree,
`research/506-s51-spread-nearperiodic-hL4-20261231`). It is one concrete
follow-up step to
[spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md),
[spread-nearperiodic-alllag-followup-506.md](spread-nearperiodic-alllag-followup-506.md),
[spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md),
and [spreadnearperiodic4-sparsepair-506.md](spreadnearperiodic4-sparsepair-506.md).
No merged note is edited, no leaf label is changed, and milestone 2 is not
claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / direct finite-exact check),
**[numerical]** (exact arithmetic on stated instances), **[model-boundary]**
(standard algorithmic cost model, not a lower bound), **[judgement]**
(interpretation), **[open]**.

## Question

For `h = L` spread near-periodic (near-constant, few defects) words, can the
full all-lag chi-autocorrelation profile be evaluated explicitly in
`O(L log L)` per read as a clean certificate/evaluator boundary in the
small-defect regime, and what is the fail-closed obstruction outside that
regime?

This is the narrow "one concrete step" suggested by the handover: formalize the
FFT/all-lag evaluator boundary, not an `O(L)` M2 certifier.

## Setup (imported)

`L = h >= 2`. Circular word `S` over a size-4 DNA alphabet with background
letter `a`, defect set `P = {x : S_x != a}`, defect count `f = |P|`. Read
`Y_j = S_{R+j}`, `R` uniform on `Z_L`, iid symmetric substitution
`epsilon = 1/20`. Mark `z_j = [Y_j != a]`, chi feature
`chi_j = (60 z_j - 3) / 56`. Constants: `p_bg = 1/20`, `p_def = 59/60`,
`E[chi|bg]=0`, `E[chi|def]=1`, `s0 = E[chi^2|bg]=171/3136`,
`s1 = E[chi^2|def]=3195/3136`. [imported: correlation/hL notes; verifier [A].]

For lag `d != 0 mod L`,
`X_d(Y) = sum_{j in Z_L} chi_j chi_{j+d}`,
`c_P(d)=|{x in P : x+d in P}|`,
`E[X_d(Y) | R] = c_P(d)`, and `E[X_0(Y)|R]=f*s1+(L-f)*s0`. [proved/imported:
correlation note Lemma 1; finite exhaustive noisy expectation check, verifier
[B].]

Define the **small-defect** (near-constant spread) regime by
`D_def(S) := f = |P| <= tau_*(L)`, where
`tau_*(L) = ceil((ln(2.5 L) + ln(8.7 L))/1.255) = Theta(ln L)` is the
sepgen small-separation scale. (This is a named regime boundary, not a claim
that `tau_*` is optimal.) [judgement: name/choice.]

## 1. Exact all-lag convolution identity (evaluator object)

**Lemma 1 (cyclic-convolution identity).** [proved]

For any vector `x in Q^{Z_L}` (in particular `x_j = chi_j(Y)`),
`X_d(x) := sum_{j in Z_L} x_j x_{j+d}` is the circular autocorrelation of `x`.
It satisfies

```
sum_{d in Z_L} X_d(x) = (sum_{j in Z_L} x_j)^2,
X_{-d}(x) = X_d(x),
```

and, over `C` with `omega_L = exp(2*pi*i/L)`,
`hat x_k = sum_{j=0}^{L-1} x_j omega_L^{jk}`,
`X_d(x) = (1/L) sum_{k=0}^{L-1} |hat x_k|^2 omega_L^{-dk}`.

*Proof.* The sum identity is `sum_{j,k} x_j x_k = (sum_j x_j)^2`. Symmetry is
the change of variables `j' = j+d`. The DFT identity is the standard circular
convolution theorem: `|hat x_k|^2 = hat x_k * overline{hat x_k}` is the DFT of
the autocorrelation. [proved algebraically; finite exact/numeric verifier check
on all binary chi-vectors up to `L=7` and structured cases, verifier [C].]  ∎

## 2. Explicit O(L log L) per-read all-lag evaluator

**Lemma 2 (FFT all-lag evaluator boundary).** [model-boundary]

Input: one read `Y` of length `L` and background `a`. Output: the full lag
vector `(X_d(Y))_{d=0}^{L-1}`.

Algorithm (explicit):
1. **Mark/chi pass** (`O(L)`): compute `z_j=[Y_j!=a]` and `x_j=chi_j` for
   `j=0,...,L-1`.
2. **Convolution pass** (`O(L log L)` arithmetic operations, standard FFT /
   cyclic convolution model): compute the DFT `hat x`, pointwise squared moduli
   `|hat x_k|^2`, and inverse DFT to obtain all `X_d(x)`.
3. **Optional profile readout** (`O(L)`): return `(X_d)_{d!=0}` as the unbiased
   all-lag statistic vector.

Therefore the full all-lag chi-autocorrelation is an explicit evaluator with
`O(L log L)` arithmetic operations per read (plus `O(L)` storage), in the
standard word-RAM/FFT cost model. It is not `O(L)`. [model-boundary: uses the
standard cyclic-convolution/FFT cost model; the identity is Lemma 1; no new
lower bound is proved.]

*Witnessed cost separation (finite, numerical/model count):* direct all-lag
evaluation costs exactly `L(L-1)` position-lag evaluations; the FFT-model count
`ceil(L log2 L)` is asymptotically smaller but exceeds `8L` at `L>=1024` and is
not `O(L)`. [numerical, verifier [D].]

## 3. Small-defect regime certificate boundary

**Lemma 3 (small-defect profile sparsity).** [proved]

Let `f = D_def(S) = |P| <= tau_*(L)`. Then

```
sum_{d!=0} c_P(d) = f (f-1) <= tau_*(L)(tau_*(L)-1),
|{d != 0 : c_P(d) > 0}| <= f (f-1) <= tau_*(L)(tau_*(L)-1) = O((ln L)^2).
```

In particular the mean all-lag profile is `O((ln L)^2)`-sparse (much smaller
than the `L-1` lag coordinates), while its unbiased evaluator remains the full
all-lag vector from Lemma 2.

*Proof.* Each ordered distinct defect pair contributes exactly one lag.  ∎
[proved; finite instances, verifier [E].]

**Corollary 3a (unique-lag small-defect instance).** [proved]

For the two-defect unique-lag family `P_{L,d0}={0,d0}` (`f=2 <= tau_*(L)` for
all relevant `L`), the profile is exactly the indicator of `{d0,-d0}`:
`c_{P_{L,d0}}(d0)=c_{P_{L,d0}}(-d0)=1` and `0` otherwise. Thus the full
profile is a 2-sparse certificate object; Lemma 2 evaluates the corresponding
noisy statistic vector in `O(L log L)` per read. [proved; verifier [F].]

**What this does not give.** [open / judgement] Lemma 2 gives an explicit
`O(L log L)` per-read evaluator of the noisy all-lag statistic vector, and
Lemma 3 shows the target mean profile is sparse in the named small-defect
regime. It does **not** give: an `O(L)` per-read evaluator; a finite-sample
noisy extractor/certifier from `n` reads within the M2 read budget; a proof
that sparse-profile extraction avoids inspecting all lag coordinates; or
milestone 2.

## 4. Fail-closed obstruction outside the small-defect regime

**Proposition 4 (remaining-regime obstruction; fail-closed).** [proved as a
boundary statement / open for closure]

Outside the named small-defect regime, i.e. when `f > tau_*(L)` (including
spread near-periodic families with `f = Theta(L)` up to `L/8`):

1. The all-lag mean profile can have `Theta(f^2)` mass and large support (e.g.
   a contiguous block of `f` defects has support containing all lags
   `1,...,f-1` and their complements). [proved, finite witness, verifier [G].]
2. Direct all-lag evaluation is exactly `L(L-1)=Theta(L^2)` per read.
   [proved count.]
3. Sparse pair enumeration is `Theta(L^2)` expected per read under the
   `epsilon=1/20` channel even at small `f`, because noise forces
   `E[Z(Z-1)] >= L^2/400-L/400`. [imported: spreadnearperiodic4 Lemma SP-2/3.]
4. The FFT evaluator of Lemma 2 still computes the full vector in
   `O(L log L)` per read, but this is not `O(L)` and no `O(L)` all-lag
   evaluator/certifier is exhibited. [model-boundary / open.]

Therefore the step is fail-closed outside the small-defect regime: no `O(L)`
per-read all-lag certificate is obtained, and the available explicit
evaluators are `O(L log L)` (FFT) or `O(L^2)` (direct / noise-pair
enumeration). No word-RAM lower bound is claimed.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL4.py`
  (stdlib-only; exact `Fraction` arithmetic for constants/profile/expectations;
  finite exhaustive noisy-expectation enumeration for small cases; numeric
  DFT/IDFT check of the convolution identity to floating tolerance; model-cost
  checks; `--mutate` flips one assertion and exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-nearperiodic-alllag-followup-506.md](spread-nearperiodic-alllag-followup-506.md)
- [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md)
- [spreadnearperiodic4-sparsepair-506.md](spreadnearperiodic4-sparsepair-506.md)
- [spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
- [sepgen-506.md](sepgen-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
