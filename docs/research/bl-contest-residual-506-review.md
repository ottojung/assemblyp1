# Audit: B=L contest residual (log-close rivals) note (#506)

- **Audit target:** `origin/research/506-s51-blcontest-20261225` at
  `53addf48ed61b1940194b47a83530063fb6df449`
  (`docs/research/bl-contest-residual-506.md`,
  `docs/research/verify_506_bl_contest_residual.py`).
- **Auditor branch/worktree:** `research/506-s51-blcontestaudit-20261225`
  in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blcontestaudit`
  (this audit commit), based on the audited target; `origin/optimal-noisy`
  is already an ancestor of the target (no merge needed).
- **Scope lock:** exactly `epsilon = 1/20`, `B = L` contest residual of the
  length-ordered tournament route, priority 6 ("B=L contest residual
  (log-close rivals) - precise statement and obstruction"). No milestone 2
  claim, no other noise rates, no Lean claim.

## 1. What was checked

- Re-read the target note and verifier from scratch (not the author).
- Re-read imported context on `optimal-noisy`: `tournament-bl-logsep-506.md`
  (Lemma S / SEP* / Theorem SEP*-TOUR), `tournament-bgl-506.md`,
  `near-twin-narrow-506.md`, and `list-completeness-map-v2-506.md` §4
  (U(b) residual, including the B=L type).
- Re-ran the verifier and mutation check:
  - `python3 -I docs/research/verify_506_bl_contest_residual.py` -> `OK: 3361 checks`.
  - `python3 -I docs/research/verify_506_bl_contest_residual.py --mutate`
    -> `MUTATION FAIL`, exit 1 (the single injected boundary mutation was
    detected; the verifier's label is confusing but the exit/failure mode is
    the intended one).
- Ran `python3 scripts/check-research-docs.py` -> passed.

## 2. Settled / residual boundary claims

1. **LO-CP / size threshold (§2.1, imported).** The formula
   `L_cp(C,k) = (1-10^-6)(1-1/C)C/R(k)` matches map v2 §4 / LO-CP.
   `R(k)=4.02/ln 2 + 42 + 6 log2 k` matches map v2 §0 (`R(39)=79.5120`,
   `R(46)=80.9410`, checked by verifier [A]). The family-constant numbers
   (`2^4137.857` for `k=39`, `2^4137.831` for `k=46`, from
   `4140 + log2(18/R(k))`) and the `C_LO(k)=1.75e13*k` numbers
   (`8.58e12`, `9.95e12`) match map v2 §4 / [K]. Correct.
2. **SEP* / tau_* separated branch (§2.2, imported).** Matches
   `tournament-bl-logsep-506.md`: Lemma S contrapositive gives SEP* for
   `tau_*(L)`-separated truths; SEP* gives Lemma C majority vote
   (`beta <= 0.41`, margin as in Lemma C / logsep Corollary); Theorem
   SEP*-TOUR gives resolution with probability >= 1-delta at `n >= C N*`
   and no exact contest. Correct as an imported sufficient condition.
3. **Residual composition (§3).** The composition is logically valid given
   the imported statements: (a) is LO-CP, (b) is SEP*-TOUR, (d) is Lemma S
   applied to a non-rotation pair with `beta > 0.40`. The note correctly
   labels this a necessary obstruction / not a failure certificate.
4. **Arithmetic spot checks.** `tau_*(64)=ceil((ln(160)+ln(556.8))/1.255)=10`;
   `tau_*(10^6)=ceil((ln(2.5e6)+ln(8.7e6))/1.255)=25`;
   `d_log(10^6)=ln(2.5e6)/1.255 = 11.7385 < 12`; `d_0(64)=5`. These match
   the note and verifier [B]. The `ln(1/f) >= 1.255` bound is certified by
   the rational/Taylor argument in verifier [B] (`f < 0.285` and
   `f * exp_up(1.255) <= 1`).

## 3. Scope / honesty

- The note states "not Lean-checked; no milestone 2 closure claim" and
  "No claim that `U_BL` is empty" / "not a failure certificate" / "No claim
  about `B > L` near-twin residuals" / "No new probabilistic or combinatorial
  closure argument". This is honest and within the #506 scope lock.
- The note is an obstruction/boundary statement (priority 6), not a
  proposer/contest resolution. It does not change any leaf label.
- `U(a)` is used as in map v2 §3 (listed-truth complement); the note's
  `U_BL` is a local name for the B=L slice of the contest residual.

## 4. Issues found and repairs

- **R-BLCR-1 (threshold precision, repaired by narrowing).** The target
  conflated "not SEP*" with `beta > 0.405`. Formally SEP* fails when
  `beta^ > 0.405`, which implies `beta > 0.40` (Lemma S hypothesis) but is
  not equivalent to `beta > 0.405`. Map v2 §4 records the residual as
  `beta > 0.405`; the sufficient Lemma-S obstruction is `beta > 0.40`.
  Repaired in place: (c) now states "no SEP* certificate:
  `beta^ > 0.405`, hence `beta(g,S) > 0.40`", and the proof states the
  map-v2 `beta > 0.405` record as a separate record rather than the same
  condition.
- **R-BLCR-2 (B=L guard omission, repaired by narrowing).** The target's
  necessary-condition list omitted two map-v2 §4 B=L guards: the table
  guard `4^L (L+1) > n` (LO-F(3)(a)) and the larger-promise escape
  "no `B' > L` has `n >= C N*(B', L, delta)`". Repaired in place by adding
  both guards to (c), qualifying the U_BL definition as assuming the B=L
  promise, and making (b) cite `N*(L,L,delta)`.
- **R-BLCR-3 (minor wording, repaired).** §2.2 first sentence said
  "resolves..." without the probability qualifier; repaired to include
  "with probability at least `1-delta` at `n >= C N*(L,L,delta)`".

No mathematical claim was strengthened. The repairs narrow/clarify the
boundary statement to match the imported map/logsep semantics.

## 5. Residual caveat (not repaired)

- The verifier's `--mutate` mode is a single injected arithmetic mutation
  (`R(39)` boundary) and reports detection as `MUTATION FAIL`/exit 1. It
  detects that mutation, but it is not a broad mutation harness. This is a
  verifier-style caveat only; the arithmetic/proof claims audited here are
  covered by the [A]-[D] checks and the cited imported lemmas.

Overall for merge into `optimal-noisy`: **PASS with repairs R-BLCR-1..R-BLCR-3 (applied in place).**
