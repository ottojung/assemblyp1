# Audit: B=L balanced-composition log-close contest residual certificate and witness (#506, exactly `epsilon = 1/20`)

Status: **independent audit note (PASS with repairs R-1..R-3 recorded; no milestone 2 closure claim).** Session 51, 2026-12-30, branch `research/506-s51-bl-balanced-logclose-contest-residual-audit-20261230`, based on `origin/optimal-noisy` (`9cc244686`). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon=1/20`).

## Audited target

- Note: `docs/research/bl-balanced-logclose-contest-residual-506.md` (commit `4701699fdb3c374bf5bc19c4e490368db134e21c`, "research: B=L balanced log-close contest residual certificate and witness (#506 M2)").
- Verifier: `docs/research/verify_506_bl_balanced_logclose_contest_residual.py` (same commit).
- Cited sources (present on `origin/optimal-noisy`): [bl-contest-residual-506.md](bl-contest-residual-506.md), [bl-logclose-profile-506.md](bl-logclose-profile-506.md), [tournament-composition-506.md](tournament-composition-506.md), [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md), [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md).

**Provenance note.** The audited commit `4701699fd` is not an ancestor of current `origin/optimal-noisy` tip (`9cc244686`); the note/verifier files are absent from the current tip. This audit was performed against the commit object content (`git show 4701699fd:...`) and recorded on a branch based on current `origin/optimal-noisy`. No claim is made that the target is merged.

## Verdict

**PASS (mathematical claims checked) with repairs R-1..R-3.** No milestone 2 closure claim. No general lower-bound claim.

## Claim-by-claim audit

### A. Scope / setting / constants
The note stays inside the #506 M2 scope lock (`epsilon=1/20`, `B=L`, `|S|=|g|=L`, primitive circular length-`L` words, unknown length to estimator, uniform C/R(k) target). Definitions of `mm`, `rot_rho`, `e_rho`, sorted profile, `d(g,S)=e_(1)`, `f=(sqrt(57)+1)/30`, `beta`, `d_log`, `d2_log`, `tau_*`, `L_cp` match cited sources (bl-contest-residual-506, bl-logclose-profile-506, tournament-bl-logsep-506, list-completeness-map-v2-506). `ln(1/f)=1.255285... >= 1.255` confirmed. `L_cp` formula matches map v2 §4 LO-CP (`(1-10^-6)(1-1/C)C/R(k)`). PASS.

### B. Proposition 2(a) (SEP* certificate subclass)
For not-rotations `S!=g*rot`, `e_(1)=d(g,S)>=1`, hence `f^{e_(1)} <= f < 0.285`. For `e_(2) >= d2_log(L)`,
`(L-1) f^{e_(2)} <= (L-1) f^{d2_log(L)} = (L-1) * exp(-ln(1/f) * ln((L-1)/0.115)/1.255) <= (L-1) * exp(-ln((L-1)/0.115)) = 0.115`.
Therefore `beta <= f^{e_(1)} + (L-1)f^{e_(2)} < 0.285 + 0.115 = 0.40`. Since the SEP* fixed-point computation has absolute error `<=0.005` (tournament-bl-logsep-506 Definition SEP*), `beta < 0.40` implies `beta^ <= beta + 0.005 < 0.405`, so the pair is SEP* and Lemma C / SEP*-TOUR applies (imported). The O(L^2) cost is profile computation (L rotations x L positions). PASS.

### C. Proposition 2(b) (residual obstruction)
Contrapositive of (a): non-SEP* implies no `beta^ <= 0.405` certificate and in this boundary `beta(g,S)>0.40`, hence not (`e_(2) >= d2_log(L)`), so `e_(2) < d2_log(L)`. Together with imported Lemma S / bl-logclose-profile this gives `e_(1)<d_log(L)`, `D_S(s),D_g(s')<tau_*(L)` for some nonzero shifts, and the profile-count bounds. The "not removed by C/R(k) for L > L_cp(C,k)" is a scope consequence (cheap phase does not settle those sizes), not a new lower bound. PASS.

### D. Proposition 2(c) (profile-sum identity / balanced same-composition)
Identity `sum_{rho=0}^{L-1} e_rho = L^2 - sum_a n_a(S)n_a(g)` is the standard expansion used in bl-logclose-profile-506 (expand Hamming distances, swap sums, count letter matches). For balanced same-composition with `4|L`, `n_a(S)=n_a(g)=L/4`, so sum is `L^2 - 4*(L/4)^2 = 3L^2/4`. The remaining-mass mean is `(3L^2/4 - e_(1)-e_(2))/(L-2) >= (3L^2/4 - d_log(L)-d2_log(L))/(L-2)` for `L>2`. PASS on the identity and the lower bound.

R-1 (minor looseness, not a mathematical error): the note writes this mean as `= 3L/4 - O(log L / L)`. Algebraically `(3L^2/4)/(L-2) = 3L/4 + 3L/(2(L-2)) = 3L/4 + 3/2 + O(1/L)`, so the actual lower bound is `3L/4 + 3/2 - O(log L/L)`, stronger than stated. The stated bound is valid but loose.

### E. Witness W1
Independently recomputed: `S=GGATGCATGCAT`, `g=GAATGCATGCAT`, `L=12`, both primitive, non-rotations, Hamming distance 1. Sorted profile `[1,2,2,10,10,10,12,12,12,12,12,12]`, `beta=0.447450516785... > 0.405`. `d_log(12)=2.7101`, `d2_log(12)=3.6340`, `tau_*(12)=7`, so `e_(1)=1 < d_log(12)`, `e_(2)=2 < d2_log(12)`, `e_(1)+e_(2)=3 < 7`. Profile sum `107 = 144 - (3*4 + 2*2 + 4*3 + 3*3)`. This is a genuine non-SEP* B=L log-close pair (SEP* certificate fails because actual beta > 0.405). PASS on the computed witness.

R-2 (wording mismatch): the note defines balanced composition as `max_a n_a(w) - min_a n_a(w) <= 1` (spread 1). W1 has compositions `A:3,C:2,G:4,T:3` and `A:4,C:2,G:3,T:3` (spread 2), so it is **not** balanced-composition by that definition. The section 3 body calls it "near-balanced composition, spread 2" (correct), but the section 3 scope line says "insufficient on some balanced-composition log-close pair" and the ledger/result repeats "balanced-composition log-close pair". This overstates the witness. The supported statement is: "insufficient on some near-balanced (spread 2) same-length log-close pair / some B=L log-close pair with near-balanced composition". Proposition 2(c)'s balanced same-composition 4|L specialization is not instantiated by W1.

### F. Verifier coverage

Original verifier (`verify_506_bl_balanced_logclose_contest_residual.py`, commit `4701699fd`) runs `OK` and `--mutate` exits 1 with `MUTATION FAIL`. Coverage is real for the listed checks but thin in two places:

R-3 (verifier coverage/mutation thinness): (i) `check_a` checks `d_log(L)+d2_log(L) <= tau_star(L) + 0.05` (slack `0.05`) rather than the actual inequality `<= tau_star(L)` / the strict `< (ln(2.5L)+ln(8.7L))/1.255` argument; this would not detect a one-off formula error. (ii) `--mutate` contains only one mutation (`assert beta(W1) <= 0.405`) and does not exercise the algebraic certificate, profile-sum identity, threshold-direction, or non-rotation/primitivity guards. The independent audit verifier below adds meaningful mutations and strict inequality checks.

## Independent audit verifier

- [verify_506_bl_balanced_logclose_contest_residual_audit.py](verify_506_bl_balanced_logclose_contest_residual_audit.py)

Checks: constants; strict `d_log+d2_log < tau_*` argument; algebraic SEP* certificate (`(L-1)*F^d2_log(L) <= 0.115`); SEP* implication `beta<0.40 => beta^<0.405`; profile-sum identity; balanced same-composition 3L^2/4 case; W1 recomputation; W1 spread-2 (not balanced-composition) classification; count bounds; sampled non-SEP* sanity. Mutation mode flips certificate direction, profile-sum, witness beta, witness balance claim, and tau-star inequality.

Run: `python3 -I docs/research/verify_506_bl_balanced_logclose_contest_residual_audit.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_balanced_logclose_contest_residual_audit.py --mutate` (prints `MUTATION FAIL`, exit 1).

## Ledger

**Question:** Independent audit of `bl-balanced-logclose-contest-residual-506.md` / its verifier (commit `4701699fd`) for #506 M2.

**Result:** PASS with repairs R-1..R-3. Proposition 2(a)-(c) algebra and the W1 finite witness are mathematically correct and within scope. R-1: the mean lower bound is written looser than necessary (`3L/4-O(log L/L)` vs actual `3L/4+3/2-O(log L/L)`); harmless. R-2: W1 is near-balanced spread 2, not balanced-composition by the note's definition; the ledger/scope sentence overstates it as "balanced-composition log-close pair". R-3: original verifier has a slack tau-star check and only one mutation; independent audit verifier adds strict checks and meaningful mutations.

**Epistemic class:** audit (mathematical recomputation + finite verifier + independent audit verifier). No new closure claim.

**Assumptions:** #506 M2 scope lock; epsilon=1/20; B=L; cited imported lemmas (tournament-bl-logsep Lemma S/SEP*, bl-logclose-profile profile identity) audited as cited, not re-proved.

**Evidence:** `python3 -I /tmp/opencode/audit_target_verifier.py` -> `OK`; `--mutate` -> `MUTATION FAIL`; independent `python3 -I docs/research/verify_506_bl_balanced_logclose_contest_residual_audit.py` -> `OK`; `--mutate` -> `MUTATION FAIL`; `python3 scripts/check-research-docs.py`.

**Failed approaches:** none.

**Recommended next packet:** if the target note is reintroduced on `origin/optimal-noisy`, apply R-2 wording fix (near-balanced/spread-2) and R-1/R-3 verifier tightening; then continue the E_2(L) contest/certificate question only under #506 M2 scope.
