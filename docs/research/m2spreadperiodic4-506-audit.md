# Independent audit of the sparse-pair / sampled-lag tradeoff packet (#506, milestone 2): PASS with repairs R-SP4-1..R-SP4-2

Status: **independent audit, research note, no Lean, no milestone
completion.** Session 51, 2026-12-27, branch
`research/506-s51-m2spreadperiodic4audit-20261226`, based on
`origin/optimal-noisy` at `e11309c8`. Audited object:
`docs/research/spreadnearperiodic4-sparsepair-506.md` with
`docs/research/verify_506_spreadnearperiodic4_sparsepair.py` on
`origin/research/506-s51-m2spreadperiodic4-20261226` at `3e2d096c`
(based on `origin/optimal-noisy` at `43f383a0`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths, `h = L >= 2`, `n` iid uniform-start oriented reads of common
length `L`, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)`). The auditor wrote none of the audited note.

Companion evidence (independent recheck): the audited verifier was run from
the target commit as `python3 -I /tmp/opencode/verify_506_spreadnearperiodic4_sparsepair.py`
(PASS, `OK: all spreadnearperiodic4-sparsepair checks passed`) and with
`--mutate` (exit 1, one flipped assertion per block [A]-[E]). I also ran
`python3 scripts/check-research-docs.py` on the current base (PASS) and
confirmed merge-cleanliness against current `origin/optimal-noisy`
(`git merge-tree` produced no conflict markers; the target adds only the two
new files).

**Overall verdict: PASS with repairs.** The note is within scope, makes no
new theorem/closure claim, and keeps proved/numerical/judgement/open
distinctions explicit. The SP-1/SP-2/SP-3/SL-1 calculations are
mathematically correct and the verifier covers the stated finite/algebraic
checks. Two repairs are needed in the target note: the SP-3 proof
justification is wrong for small `L` (the bound is still true), and the
SL-1 sampling model should be stated as independent uniform draws with
replacement. No merged note is edited and no leaf label is changed by this
audit.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Scope lock intact (`epsilon = 1/20`, `h = L`, unknown length, `O(nL)`, uniform in `B,L,delta`) | **PASS** |
| 2 | No new theorem / no milestone-2 closure / no general lower bound claimed | **PASS** |
| 3 | Lemma SP-1 sparse-pair correctness and `O(L+Z^2)` cost | **PASS** (exact pair enumeration identity; sum/count identities checked) |
| 4 | Lemma SP-2 exact marked-count moments | **PASS** (Bernoulli/variance algebra correct; exhaustive channel enumeration in verifier [B]) |
| 5 | Corollary SP-3 lower bound `E[Z(Z-1)] >= (L^2-L)/400` | **PASS with repair R-SP4-1** (statement true; proof justification incorrect for small `L`) |
| 6 | SL-1 sampled-lag SNR/read-cost tradeoff | **PASS with repair R-SP4-2** (algebra correct; sampling model should be explicit) |
| 7 | Epistemic labels (proved/numerical/judgement/open) | **PASS** |
| 8 | Verifier `python3 -I ...` | **PASS** |
| 9 | Verifier `--mutate` | **PASS** (exit 1; [A]-[E] flipped) |
| 10 | `python3 scripts/check-research-docs.py` (base) | **PASS** |
| 11 | Merge-clean vs `origin/optimal-noisy` | **PASS** (no merge-tree conflicts; only two new files) |

## 1. Claim-by-claim check

### 1.1 Lemma SP-1 (sparse-pair routine)

Correct. For marked positions `pos(1) < ... < pos(Z)`, the double loop
enumerates every ordered marked pair `(pos(i), pos(j))` exactly once and
adds 1 to `N((pos(j)-pos(i)) mod L)`. This is exactly
`N(d) = sum_{j in Z_L} z_j z_{j+d}`. The diagonal `i==j` gives `Z`
contributions to `N(0)`; off-diagonals give `Z(Z-1)` contributions over
`d != 0`; hence `sum_d N(d)=Z^2`. Cost is `O(L)` for zeroing/collection plus
`Z^2` pair increments. Verifier [A] exhaustively checks all binary vectors
of lengths 2..9 and several structured larger cases; [D] checks the count
identities. No issue.

### 1.2 Lemma SP-2 (exact moments)

Correct. `Z = sum_j z_j` with independent Bernoulli variables,
`P(z_j=1)=p_bg=1/20` on background and `p_def=19/20` on a defect. Thus
`E[Z] = (L-f)p_bg + f p_def = L/20 + 9f/10`. Also
`p_bg(1-p_bg)=p_def(1-p_def)=19/400`, so `Var(Z)=L*19/400` and
`E[Z(Z-1)] = E[Z^2]-E[Z] = Var(Z) + (E[Z])^2 - E[Z]`. Verifier [B] checks
the variance identity and exhaustively enumerates all `2^L` read
realizations weighted by exact channel probabilities for `L=2..10`, `f<=4`
(including a shifted defect set), matching `E[Z]`, `E[Z^2]`, and
`E[Z(Z-1)]`.

### 1.3 Corollary SP-3 (noise-forced quadratic cost)

The stated bound is true:

```
E[Z(Z-1)] >= L^2/400 - L/400,   (L>=2, f>=0), equality at f=0.
```

At `f=0`, `E[Z]=L/20` and the formula gives equality identically. For
`f>=1`, write `x0=L/20`, `x=E[Z]=x0+9f/10 >= x0`. Then

```
E[Z(Z-1)] - (L^2/400 - L/400)
  = (x^2 - x + 19L/400) - (x0^2 - x0 + 19L/400)
  = (x-x0)(x+x0-1)
  = (9f/10)(L/10 + 9f/10 - 1).
```

Since `f>=1` and `L>=2`, `L/10 + 9f/10 - 1 >= (2+9)/10 - 1 = 1/10 > 0`, so
the difference is strictly positive.

**Repair R-SP4-1 (proof justification).** The note's proof says "the
derivative of `x^2-x` is positive for `x >= 1/2`", but for `L<10` and
`f=0` one has `E[Z]=L/20 < 1/2` (and `x^2-x` is not monotone on
`[L/20, 1/2]`), so this justification is invalid as written. Replace the
monotonicity sentence with the factorization above (or an equivalent
complete argument). The verifier [C] already checks the algebraic identity
and the bound for `L<=499`, `f<=L`, and spot-checks larger `L`; the
algebraic fix makes the "proved" label accurate for all `L>=2`.

The consequence "expected cost `Theta(L+L^2)=Theta(L^2)` per read under the
`epsilon=1/20` channel, for every defect count `f in [0,L/8]`" is correct
given the bound. The Chernoff-smallness judgement for the `Z=O(sqrt(L))`
event is appropriately labelled [judgement] and not re-proved.

### 1.4 Lemma SL-1 (sampled-lag tradeoff)

The QS/SNR algebra is correct. For a symmetric single-lag chi-quadratic
kernel `K(r)=K(-r)=1`, others 0 (with `r != L/2`), Proposition QS gives
`E Q_K = K(d0)+K(-d0) = 2` at the true lag and
`Var Q_K = (L s0^2/2) * ((1+1)^2 + (1+1)^2) = 4 L s0^2`, hence
`SNR = 4/(4 L s0^2)=1/(L s0^2)`. The directed sum is
`1/(L s0^2)+1/(L s0^2)=2/(L s0^2)`, matching the QS total. Verifier [E]
checks this identity exactly.

For `q` independent uniform draws from the `m_u=(L-1)/2` undirected
nonzero lag classes (odd `L`), linearity of expectation gives expected
true-lag hit count `q/m_u` and expected per-read SNR contribution
`(q/m_u)/(L s0^2)=2q/(L(L-1)s0^2)`. The resulting read count and the
invariant total work proxy `m_reads * q * L = Theta(L^3 ln L)` are
algebraically correct. The comparison to direct `Theta(L^3 ln L)` and FFT
`Theta(L^2 ln L log L)` matches Lemma ALL-2 of
[spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md).

**Repair R-SP4-2 (sampling model clarity).** The note says "samples `q`
independent uniform undirected lags per read" but does not say "with
replacement". The expectation formula as written is exact for `q`
independent uniform draws with replacement (or for the sum of `q` single-lag
statistics). State this explicitly to avoid reading it as without-replacement
sampling (where the same first-moment formula holds for the sum, but the
per-draw independence wording would be less direct).

## 2. Scope / non-claims

- Scope lock is reproduced verbatim in meaning (epsilon 1/20, h=L, unknown
  length, uniform start, estimator gets neither h nor B, uniform in B>=L and
  0<delta<=1/8, O(nL) word-RAM). No other noise rate is considered.
- The note explicitly does **not** prove Conjecture ALL-C, does **not** give
  a word-RAM lower bound, and does **not** close milestone 2. Ledger and body
  are consistent.
- The result is negative for the sparse-pair route and neutral for random
  sampling; it does not claim a lower bound beyond that route.
- No merged note is edited; the target commit adds only the two new files.

## 3. Verifier / checks

- `python3 -I verify_506_spreadnearperiodic4_sparsepair.py`: PASS (`OK: all spreadnearperiodic4-sparsepair checks passed`).
- `python3 -I verify_506_spreadnearperiodic4_sparsepair.py --mutate`: PASS as mutation test (exit 1; errors reported for [A]-[E]).
- `python3 scripts/check-research-docs.py` (base `origin/optimal-noisy`): PASS.
- Merge-clean against `origin/optimal-noisy`: PASS (`git merge-tree` no conflicts; new files only).

## 4. Evidence / residual risk

The mathematical content is small and local: SP-1 is a counting identity,
SP-2 is an exact Bernoulli moment calculation, SP-3 is an elementary
inequality (with the factorization fix), and SL-1 is a QS linearity
calculation. The main residual risk was the R-SP4-1 proof justification;
after the factorization repair the claim is fully proved. The larger
conjectural frontier (Conjecture ALL-C / any non-quadratic structural
method) is explicitly left open, which is appropriate.

## 5. Recommended next packet

1. Apply R-SP4-1 and R-SP4-2 to
   `docs/research/spreadnearperiodic4-sparsepair-506.md` on the target
   branch (proof factorization; explicit with-replacement sampling model).
2. Then re-audit the repaired note (expected to be a quick PASS if only
   those text fixes are made).
3. Research direction remains the one named in the note: a structural method
   that separates defect-defect signal from noise-noise pairs without
   materializing all marked pairs, or a lower bound/obstruction showing why
   that separation is impossible within the `O(nL)` budget (S1-S3 / ALL-C).
