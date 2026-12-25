# Review: `blgt-contest-residual-506.md` / `verify_506_blgt_contest_residual.py`

Audit target (read-only): `origin/research/506-s51-blgtcontest-20261225` at
`74f18390ce1a54668b0d4e499d675540f2170d4b` ("research: B>L near-twin contest residual obstruction (#506)").
Audit branch: `research/506-s51-blgtcontestaudit-20261225` (based on that commit;
`origin/optimal-noisy` is an ancestor, no merge needed). Scope: #506, exactly
epsilon=1/20, B>L near-twin contest residual (priority 6), obstruction statement only.

## Files audited

- `docs/research/blgt-contest-residual-506.md` (94 lines)
- `docs/research/verify_506_blgt_contest_residual.py` (253 lines)

## References cross-checked

- `docs/research/joint-input-linear-goal-506.md` (scope lock)
- `docs/research/tournament-bgl-506.md` (TOUR2_B, near-twin definition, Lemma M/R, kappa)
- `docs/research/near-twin-narrow-506.md` (same-length exclusion Cor 1, Cor 2, Guard T / TOUR3_B, Cor 3)
- `docs/research/uniform-near-twin-contest-506.md` (TOUR5_B, Theorem G, Cor A, residual R1-R3)
- `docs/research/near-twin-residual-506.md` (Theorem R, Cor N1, Proposition E)
- `docs/research/cross-length-near-twin-506.md` (Lemma J / cross-length setup, cited by note)
- `docs/research/bl-contest-residual-506.md` (B=L analogue, scoping comparison)
- `docs/research/list-completeness-map-v2-506.md` (context)

## (1) Boundary/obstruction statement correct and scoped to B>L near-twin residual

**PASS.**

- Scope is explicit: B>L known, truths S in C_B (primitive circular, singleton
  own-length L-spectrum fibre, length between L and B), cross-length near-twin
  contest residual of the length-ordered / B-known tournament route. It does not
  touch B=L (deferred to `bl-contest-residual-506.md`), does not change leaf
  labels, and does not claim list completeness.
- The residual definition U_{B>L} is the right object: truths not resolved by the
  recorded sufficient conditions (§2: cheap phase / TOUR2'_B, Guard T / TOUR3_B)
  together with the fast menu of uniform-near-twin-contest / near-twin-residual
  (Theorem G, aggregated/menu certificates of TOUR5_B). This matches the
  intended "contest residual for the linear-time route" (the slow O(n B L) exact
  fallback is not counted as resolving the residual, and §5 states it remains open).
- Imported definitions match sources: near-twin is D_B(q_S,q_g) < kappa L/B^3,
  kappa = 18.08/(C c_B) (tournament-bgl Def / near-twin-narrow §1). C_B / C_506(L)
  usage matches near-twin-narrow.
- Proposition (a)-(b) are direct contrapositive/composition of TOUR2'_B (Thm TOUR2
  item 2 / Cor 3 of near-twin-narrow) and TOUR3_B / Guard T (Thm T). Same-length
  exclusion is correctly cited as Lemma S / Cor 1 of near-twin-narrow:
  D_B >= (98/225)/h^2 >= (98/225)/B^2 > kappa L/B^3.
- Proposition (c) correctly collects necessary conditions: cross-length near-twin
  (a + same-length exclusion), Cor 2's lcm/BL threshold, Guard T failure form
  (Thm T / §4), and TOUR5_B residual class R1-R3 (Thm 5 / Cor A / repair R-UN-5
  combined dispatch; Guard T already handled by b). R1-R3 are reproduced
  accurately (Gamma > G0; L*lcm^2/B^4 > 5.5e8; every aggregated menu item fails,
  including the f_* Cor-A inequalities).
- Proposition (d) correctly imports Theorem R (near-twin-residual): tiny g0,
  large quotients, k(S,g) <= g0, N = L-k+1 > L(1-2e-9) so spanning-separating-set
  branch impossible, beta(f_*) > 2.1e7*g0^2*(1-2e-9)-1 >= 2.09e7, every product
  contrast fails, and all but g0 distinct windows carry D!=0.
- Proposition (e) correctly imports Cor N1 (equal level-(L-1) laws => g0>=L,
  contradicting R2) and Proposition E (explicit family is a genuine near-twin for
  large a but Gamma <= 8.07e4 < G0, hence resolved by Theorem G; also fails R2).
  The "resolved" wording is compressed but mathematically correct (both routes
  resolve it).

Non-blocking notes (no repair required):
- (c) lists the near-twin/Cor-2 lcm lower bound and separately lists R2; R2 is
  stronger for B>=3, but listing both necessary conditions is harmless.
- "n >= C N*(B,L,delta) in the TOUR2_B/TOUR5_B regime" is informal but inherits
  the cited theorems' constant/regime hypotheses; appropriate for a necessary-condition
  obstruction statement.

## (2) Verifier rerun + mutation

**PASS.**

Commands run in this worktree (foreground):

```
python3 -I docs/research/verify_506_blgt_contest_residual.py
# OK: 47671 checks passed
# exit 0

python3 -I docs/research/verify_506_blgt_contest_residual.py --mutate
# FAIL: 1 failures / 47671 checks
#  - A BL same-length threshold (mut)
# MUTATION FAIL (expected)
# exit 1
```

Mutation is real (the `mut_factor` is applied to the checked threshold and the
test fails; script exits nonzero on mutation).

## (3) Arithmetic checked

**PASS (spot-checked; matches verifier).**

- c_B = ln2/(684*v5), v5=45472/855=53.1830409...; 684*v5=36377.6;
  c_B = 0.6931471805599453/36377.6 = 1.9054230640832415e-05. OK.
- C*c_B = 3e14 * 1.9054230640832415e-05 = 5.716269192249724e9. OK.
- kappa = 18.08 / (C*c_B) = 3.162902129331726e-09. OK.
- (98/225)/kappa = 0.435555.../3.162902129331726e-09 = 1.377067648e8 (>1.377e8). OK.
- G0 = 0.0111*C = 3.33e12. OK.
- G0/kappa = 3.33e12/3.162902129331726e-09 = 1.052843e21 (>1.052e21). OK.
- Guard-T coefficient (9/4)*C*c_B = 2.25*5.716269192249724e9 = 1.286160558006188e10
  (in (1.286e10, 1.287e10)). OK.
- Guard-T log form: 4^L*L > rhs => 2L + log2(L) > log2(rhs_coeff) + 3*log2(B);
  log2(rhs_coeff)=33.58..., giving L > 1.5*log2(B) + 16.79 - 0.5*log2(L). OK.
- R2 => small g0: g0 < sqrt(L/5.5e8), so g0 < 2 for L < 2.2e9. Boundary:
  sqrt((2.2e9-1)/5.5e8) < 2, sqrt(2.2e9/5.5e8)=2. OK.
- N/L > 1-(k-1)/L > 1-2e-9 for L>=10^6 (since k-1 < sqrt(L/5.5e8)). OK.
- beta lower bound: 2.1e7*g0^2*(1-2e-9)-1 >= 20999998.958 for g0=1 (>=2.09e7),
  scales as g0^2. OK.
- R2 forces quotient > sqrt(5.5e8*L) > 5.5e8 when L > 5.5e8; R2 impossible for
  L<=5.5e8 since lcm^2/B^4 <= 1. OK.
- Verifier [D] sanity checks: same-length TV lower bound => not near-twin
  (98/225)/h^2 > kappa*LL/B^3; cross-length gcd/lcm identities and Lemma GCD
  implication. Consistent with imported Lemma S / Lemma GCD.

## (4) No closure/milestone-2 claim

**PASS.**

Status line says "small exact research note (obstruction statement); not
Lean-checked; no milestone 2 closure claim." Body states "No leaf label is
changed and milestone 2 is not claimed." §5 explicitly disclaims: U_{B>L} empty,
any near-twin truth failing the full tournament, milestone 2 closure, B=L
resolution, any new probabilistic/combinatorial closure argument, and claims
that the O(nBL) exact fallback / O(nL) exact contest are solved. The conclusion
is only a necessary-condition obstruction boundary.

## Scope / hygiene

- No Lean files changed; no axioms/sorries/admits introduced.
- No `main` edits; no GitHub posting.
- Changes are one research note + one verifier (target) plus this review.
- Work is on `research/506-s51-blgtcontestaudit-20261225` based on the target
  commit (which is based on `origin/optimal-noisy`).

## Merge check

`git merge-tree --write-tree origin/optimal-noisy HEAD` (after this review commit)
should be clean (this branch adds only the target note+verifier already on the
target commit plus this review file; no overlap with optimal-noisy beyond the
common ancestor). Checked before push (see commit message / command transcript).

Overall for merge into `optimal-noisy`: **PASS.** The B>L near-twin contest
residual is stated correctly as a composed necessary-condition obstruction,
properly scoped (no B=L, no milestone-2 closure), arithmetic/verifier/mutation
all check out, and the imported Theorem R / TOUR5 / Guard-T boundaries are
represented faithfully.
