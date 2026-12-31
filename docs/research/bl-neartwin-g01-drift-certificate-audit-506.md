# Audit: `B>L` near-twin g0=1 drift-B4 discharge certificate (#506 M2)

Status: **independent audit note; not Lean-checked; no milestone 2 closure claim.** 2026-12-31, session 51 audit pass.

Audited target: commit `0aed81a6b53f255bd72263ded47b33e51f8c8f42` (`research/506-s51-neartwin-residual6-20261231`, based on `origin/optimal-noisy`) in worktree `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_neartwin_residual6_506`.

Audited files:
- `docs/research/bl-neartwin-g01-drift-certificate-506.md`
- `docs/research/verify_506_bl_neartwin_g01_drift_certificate.py`

Scope lock (unchanged): exactly `epsilon = 1/20`, `lambda = 14/15`, `C = 3 x 10^14`, `B > L >= 2`, unknown true lengths `L <= |S|,|g| <= B`, promise `n >= C*N*(B,L,delta)`, `0 < delta <= 1/8`, `g0=gcd(|S|,|g|)=1`, near-twin residual candidate regime as in [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md). No M2 closure claim. No general lower bound.

## What was checked

1. **Original verifier + mutation.**
   - `python3 -I docs/research/verify_506_bl_neartwin_g01_drift_certificate.py` in the source worktree: `OK` (sanity: pass=105 fail=0, toy range only).
   - `python3 -I docs/research/verify_506_bl_neartwin_g01_drift_certificate.py --mutate`: `MUTATION FAIL: Q_B`, exit 1.

2. **Constants/scope.** `v5=45472/855`, `c_B=ln 2/(684*v5)`, `kappa=18.08/(C*c_B) ~ 3.163e-9`, `G0=0.0111*C=3.33e12`, `Q_LC=4.2e-4*C=1.26e11`, `Q_B=2.1e7` match the scope lock / imported notes.

3. **g0=1 => k=1 forcing.** Under R2, `g0 < sqrt(L/5.5e8) < 2` for `L < 2.2e9`, hence `g0=1`; Lemma K gives `k(S,g) <= g0`, hence `k=1`. This matches [bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md) and [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md). The note correctly states this as imported/proved, not new.

4. **Drift bound.** `Drift_T(L) = (1/L) E_s ||n_T(s;L)-L*p_T||_2^2 = (1/L) sum_x Var_s(n_{x,T}(s;L))` is the same definition as [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md). The Cauchy-Schwarz bound `beta_T(f) <= Drift_T(L)` is the proved Lemma §4 there; the audit verifier independently rechecks it on sampled words/contrasts.

5. **D-DRIFT-B4 algebra.** For g0=1,k=1 the greedy/minimal separating set is singleton, so `N=L` and `lcm=|S||g|`. Corollary A B^4 form ([uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)) is `(1+beta)(L/N)(lcm/B^2)^2 <= Q_B`, which specializes to `(1+beta)*lcm^2 <= Q_B*B^4`. Since `beta(f_*) <= Dmax`, the certificate condition `(1+Dmax)*lcm^2 <= Q_B*B^4` is sufficient. Algebraically correct.

6. **D-DRIFT-2PT algebra.** Corollary A two-point form is `(1+beta)*Gamma/N <= Q_LC`; with `N=L` this is `(1+beta)*Gamma <= Q_LC*L`. The note correctly marks this route as needing `Gamma` (or a certified upper bound), i.e. not purely a word-drift check unless the near-twin bound is supplied.

7. **Cost claim.** The sliding-window computation is `O(|T|*|Sigma|)` time / `O(|Sigma|)` working memory (or `O(|T||Sigma|)` with stored counts) and is linear in `|T|` for fixed DNA alphabet. The verifier checks direct == sliding exact equality on sampled words.

8. **Toy sanity search.** The original verifier's sanity range uses lengths 4..10 and `B` within +5 of max length; in that toy range `Q_B*B^4` dominates `(1+Dmax)*lcm^2`, so passes are expected and the reported `105 pass / 0 fail` is not evidence about the real residual regime. The note and verifier output both label this as toy-only. No false regime claim.

## Audit result

**PASS (defensible).** The commit is a small exact certificate/packaging note with a finite verifier. Its claims are correctly scoped: discharged subclass only, imported/proved implications cited, no real residual witness, no M2 closure, no general lower bound. The arithmetic/certificate logic checked out under the stated g0=1,k=1 residual-regime preconditions.

## Residual caveats (not failures)

- Not Lean-checked (as stated).
- P0/P2 semantic preconditions (`C_B` membership, non-rotation, promise context) are assumed/externally checked, not decided by the finite verifier.
- The D-DRIFT-B4 route is sufficient but not shown necessary or satisfiable by any real `R_{B>L}` candidate.
- The toy sanity search has no failing examples in its tiny range because the inequality is loose there; this is harmless given the explicit "toy only" labeling.

## Audit evidence

- Original verifier: `python3 -I docs/research/verify_506_bl_neartwin_g01_drift_certificate.py` -> `OK`.
- Original mutation: `--mutate` -> `MUTATION FAIL: Q_B`, exit 1.
- Audit verifier: `python3 -I docs/research/verify_506_bl_neartwin_g01_drift_certificate_audit.py` -> `AUDIT OK`.
- Audit mutation: `--mutate` -> `MUTATION FAIL: ...`, exit 1.
- `python3 scripts/check-research-docs.py` passes.
