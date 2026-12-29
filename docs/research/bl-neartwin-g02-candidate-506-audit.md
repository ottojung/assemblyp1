# Independent audit: B>L near-twin g0=2 (L > 2.2e9) actual candidate R1/near-twin/menu check (506)

Status: independent audit note (not Lean-checked). Session 51, 2026-12-29.
Audited target: `origin/research/506-s51-bl-neartwin-g02-candidate-20261229` @ `40dbec53a5e266230597b90afb5ca188ae8dd566` (target branch / commit as supplied).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, `B > L`, branching allowed,
`n` iid uniform-start oriented reads of common length `L`, estimator gets
neither `h` nor `B`; no closure claim).

## Files audited

- `docs/research/bl-neartwin-g02-candidate-506.md`
- `docs/research/verify_506_bl_neartwin_g02_candidate.py`

Reference notes checked for consistency:
- [bl-neartwin-g01-spreadnext-506.md](bl-neartwin-g01-spreadnext-506.md)
- [bl-neartwin-g01-spreadnext-506-audit.md](bl-neartwin-g01-spreadnext-506-audit.md)
- [bl-neartwin-g01-witness4-506.md](bl-neartwin-g01-witness4-506.md)
- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [near-twin-narrow-506.md](near-twin-narrow-506.md)

## Checklist

1. **Concrete g0>=2 pair construction / structural identities correct?** PASS.
2. **Singleton-fibre (two-block Eulerian uniqueness) / R2 / marker claims correct?** PASS.
3. **A-count lower bound and R1 proof correct?** PASS.
4. **Near-twin refutation for this candidate correct?** PASS.
5. **No closure claim / no scope drift (`epsilon=1/20` only)?** PASS.
6. **Verifier run and mutation/non-vacuity behavior?** PASS with minor repair (R-002).
7. **`python3 scripts/check-research-docs.py` passes?** PASS.

## Mathematical review

### Regime/constants/scope

Constants match the residual/spreadnext notes: `epsilon=1/20`,
`lambda=14/15`, `K = lambda I + (1-lambda)Pi` with entries `57/60` identity
and `1/60` otherwise (`lambda + (1-lambda)/4 = 57/60`), `C=3x10^14`,
`v5=45472/855`, `c_B=ln 2/(684*v5) = 1.905423e-5`,
`kappa=18.08/(C*c_B) = 3.162902e-9`, `G0=0.0111*C=3.33e12`,
`Q_LC=4.2e-4*C=1.26e11`, `Q_B=2.1e7`. No other noise rate is considered.

### Concrete pair construction (§2)

`L=3,000,000,000 > 2.2e9`, `B=2^41=2,199,023,255,552 > L`.
`h=|S|=B-2=2,199,023,255,550`, `h'=|g|=B-6=2,199,023,255,546`.
`g0=gcd(h,h')=gcd(B-2,B-6)=gcd(B-6,4)=gcd(even,4)=2` (since `B=2^41` is
divisible by 4). `a=h/g0=2^40-1=1,099,511,627,775`,
`b=h'/g0=2^40-3=1,099,511,627,773`,
`lcm_lengths=lcm(h,h')=a*b*g0=h*h'/2`.
`S=A^p C^q`, `p=B/2+1=1,099,511,627,777`, `q=B/2-3=1,099,511,627,773`,
`p+q=h=B-2`.
`g=A^{p'}C^{q'}`, `p'=B/2-1=1,099,511,627,775`,
`q'=B/2-5=1,099,511,627,771`, `p'+q'=h'=B-6`. All identities check.

Primitivity: `gcd(p,q)=gcd(2^40+1,2^40-3)=gcd(2^40-3,4)=1` (since
`2^40-3 ≡ 1 mod 4`), and `gcd(p',q')=gcd(2^40-1,2^40-5)=gcd(2^40-5,4)=1`
(`2^40-5 ≡ 3 mod 4`). A two-block word `A^p C^q` is a nontrivial repetition
iff `gcd(p,q)>1`, so both are primitive circular.

Lengths/coprime quotient: `gcd(a,b)=gcd(2^40-1,2^40-3)=gcd(2^40-3,2)=1`.
`k=1` because letter compositions differ (`p!=p'`).

### Singleton-fibre / R2 / marker (§2, §6)

For `A^p C^q` with `p,q>=L`, the cyclic L-window multiset is
`{A^L: p-L+1, C^L: q-L+1} union {A^r C^{L-r}, C^r A^{L-r}: r=1,...,L-1}`.
The de Bruijn order-(L-1) graph is the figure-8: only `A^{L-1}` and `C^{L-1}`
have self-loops (multiplicities `p-L+1`, `q-L+1`) and one boundary edge out
(to `A^{L-2}C` / `C^{L-2}A` respectively); every mixed vertex has
in=out=1 on the unique boundary path. Hence the Eulerian circuit is unique up
to rotation and parallel-edge identity, so the cyclic word is determined up to
rotation. This is the same argument as witness4/spreadnext and is mechanically
checked by the verifier on small same-family instances (`B in {24,28,32}`).

R2: `g0 < sqrt(L/5.5e8) <=> 2 < sqrt(5.4545)=2.3355` yes.
Drift/menu (`m=1`): `L > Q_B*g0^2-4 = 83,999,996` yes.
Generalized B marker: `G0*g0^2/(kappa*L) = 1.332e13/9.489 = 1.4037e12`;
actual `B=2.199e12 > 1.404e12` yes.

### Explicit D formula (§3)

With `prod=h*h'=(B-2)(B-6)=2*lcm_lengths`, `h-h'=4`, `p-p'=2`, `q-q'=2`:
- `A^L` numerator: `((p-L+1)h' - (p'-L+1)h) = 2h - 4(p-L+1) = 2(B-2) - 4(B/2+1) + 4L - 4 = 4L-12`.
- `C^L` numerator: `((q-L+1)h' - (q'-L+1)h) = 2h - 4(q-L+1) = 2(B-2) - 4(B/2-3) + 4L - 4 = 4L+4`.
- mixed numerator: `h'-h = -4` for each of the `2(L-1)` mixed windows.
- mass sum: `(4L-12) + (4L+4) + 2(L-1)*(-4) = 0`.

So `D = p_S-p_g` is as stated and
`TV(p_S,p_g) = (1/2)(|4L-12|+|4L+4|+8(L-1))/prod = (8L-8)/prod ~ 8L/B^2`.

### A-count lower bound and R1 (§4)

The projection is valid: `N_A(y)` under independent K-noise gives
`TV(q_S,q_g) >= |q_S(E_A)-q_g(E_A)|` for `E_A={N_A >= 0.9L}`.
Hoeffding bounds (independently rechecked):
- `A^L` source, mean `0.95L`: `P_A(E_A^c) <= exp(-2*0.05^2*L)=exp(-0.005*L)`.
- `C^L` source, mean `L/60`: negligible (dropped conservatively in lower bound).
- mixed `A^r C^{L-r}`, mean `mu(r)=r*14/15 + L/60 <= 0.894L` for
  `r <= 0.94L`: `P_r(E_A) <= exp(-2*0.006^2*L)=exp(-0.000072*L)`;
  at most `0.06L` remaining `r` contribute `<=1` each.

Mixed-window symmetry is correct (`A^r C^{L-r}` and `C^r A^{L-r}` have the
same N_A distribution by iid per-position noise, and reversing `r <-> L-r`
identifies the two mixed families). Therefore
`q_S(E_A)-q_g(E_A) = (1/prod)((4L-12)P_A(E_A) + (4L+4)P_C(E_A) - 8*sum_{r=1}^{L-1}P_r(E_A)) >= (1/prod)(3.52L - 29)` (conservative; the exact decomposition gives `3.52L - 12 - o(1)`).

Hence `TV(q_S,q_g) >= (3.52L-29)/prod`,
`D_B(q_S,q_g) >= TV^2/2 >= (3.52L-29)^2/(2*prod^2)`,
and `Gamma = D_B*lcm_lengths^2 = D_B*prod^2/4 >= (3.52L-29)^2/8 = 1.394e19 > G0 = 3.33e12`.
R1 is proved for this candidate.

### Near-twin refutation (§5)

Near-twin threshold: `kappa*L/B^3`, `log2 = log2(kappa*L) - 123 = 3.246 - 123 = -119.754`.
A-count lower bound: `D_B(q_S,q_g) >= gamma_lower/lcm_lengths^2`,
`log2 = log2(1.394e19) - 162 = 63.596 - 162 = -98.404`.
Gap = 21.35 bits (>= 20). Therefore `D_B(q_S,q_g)` is at least `~2^21` times
the near-twin threshold and the near-twin inequality is refuted for this
candidate. The proof is a lower bound (it does not decide the exact D_B).

The clean-law asymptotic `D_B(p_S,p_g) ~ 4L/B^3` (`log2 ~ -89.52`) is above the
near-twin threshold as well; the note correctly labels it as an
upper/asymptotic clean-law comparison and uses data processing only in that
direction.

### Remaining menu/target items (§6)

- R2: pass (above).
- R3-spread: the two-block beta formula is the standard one
  (`beta = 2*Var(N_A)/L >= 2L*p*q/h^2 - 2L^2/h = (L/2)(1-(p-q)^2/h^2)-2L^2/h`,
  with `p-q=4`), giving `beta_lb ~ 1.492e9` for both S and g (independently
  computed). This is far above `Q_B=2.1e7`.
- spread-out difference: automatic for `k=1` (witness4 lemma) — consistent.
- Guard T: `2*L + log2(L) = 6.0e9` vs `log2(2.25*C*c_B)+123 = 156.6` — fails.
- Promise n: `log2(3*C*c_B) + 164 - log2(L) = 166.5` — astronomically large.
- two-point target: `(1+beta_lb)*gamma_lower >= (1+1.49e9)*1.394e19 = 2.08e28 >> Q_LC*L = 3.78e20` — violated.
- B^4 sufficient condition: `(1+beta_lb)*((prod/2)^2/B^4) ~ (1.49e9)*0.25 = 3.73e8 >> Q_B=2.1e7` — violated.

## Repairs

- **R-001 (minor, note arithmetic reporting).** §6 and §7 report
  `beta_S, beta_g ~ 3.74e8` and use `3.74e8` in the target/B^4 displayed
  arithmetic. The stated formula gives `beta_lb ~ 1.492e9` for this candidate
  (`L/2 - 2L^2/h`). The inequality direction and all conclusions are unchanged
  (and stronger); the verifier's `beta lower bound > 3.7e8` check passes.
  Repair: correct the reported beta value (or state it as a lower bound) and
  update the displayed target/B^4 arithmetic consistently.
- **R-002 (minor, verifier hygiene).** `--mutate` flips `kappa *= 1.01`, but
  this is caught immediately by the constant-range check
  `3.162e-9 < kappa < 3.164e-9`; the end-of-function guard
  `ratio < 3.15e8` would not catch this mutation (mutated ratio is ~3.131e8).
  Thus mutation mode confirms constant-range enforcement but does not exercise a
  semantic sensitivity of the near-twin/R1 claims. Repair: use a mutation that
  survives range checks and breaks a semantic assertion (e.g. scale kappa by a
  large factor, or perturb the R1/gamma lower-bound formula), or tighten the
  end guard.

## Verifier reproduction

Commands run in the audited worktree:

- `python3 -I docs/research/verify_506_bl_neartwin_g02_candidate.py` -> `OK`
- `python3 -I docs/research/verify_506_bl_neartwin_g02_candidate.py --mutate` -> `MUTATION FAIL`, exit 1
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`

## Verdict

**PASS with repairs (R-001, R-002).**

The concrete g0=2 pair construction, singleton-fibre figure-8 argument, R2 and
marker arithmetic, A-count/Hoeffding lower bound, R1 proof, and near-twin
refutation for this candidate are mathematically correct and reproduced by the
verifier. The note correctly makes no closure claim and stays within the
`epsilon=1/20` scope lock. R-001 is a numeric reporting error for beta (the
actual bound is stronger); R-002 is a mutation-hygiene weakness. Neither
affects the audited claims.

## Ledger

**Question:** Independent audit of
`origin/research/506-s51-bl-neartwin-g02-candidate-20261229` @
`40dbec53a5e266230597b90afb5ca188ae8dd566` (g0=2 near-twin actual candidate
check, 506).

**Result:** PASS with repairs. Structural construction, D formula, A-count
projection/R1 lower bound, and near-twin refutation are correct; the candidate
is not a residual near-twin and no closure is claimed. R-001: reported beta is
~3.74e8 but formula gives ~1.49e9 (stronger; no conclusion change). R-002:
`--mutate` is caught by constant-range check, not by a semantic claim.

**Epistemic class:** audit (independent arithmetic/proof recheck + verifier
reproduction). Not a Lean proof. Not a residual member. Not a g0>=2 closure.

**Assumptions:** scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B>L>=2`; candidate parameters as stated.

**Evidence:** audited commit `40dbec53a5e266230597b90afb5ca188ae8dd566`;
`python3 -I docs/research/verify_506_bl_neartwin_g02_candidate.py` -> `OK`;
`--mutate` -> `MUTATION FAIL` (exit 1, caught by kappa range check);
`python3 scripts/check-research-docs.py` -> pass; independent Python
recomputation of Hoeffding/beta/marker/gap values.

**Failed approaches:** none (audit packet).

**Recommended next packet:** apply R-001/R-002 as small repairs on the target
branch if desired; then pursue the note's own next packet (larger-B g0>=2
candidate where the A-count lower bound falls below the near-twin threshold,
or a general g0>=2 obstruction in the R2-admissible regime).

**Branch and commit:** `research/506-s51-bl-neartwin-g02-candidate-audit-20261229` @ (this commit).
