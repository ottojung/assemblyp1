# BAL pair-meter boundary 82: mixed start/end letter-collapsing pair sets are signal-dead on the whole BAL P=AC class, fail-closed as r-meters (#506 M2, epsilon=1/20)

**Status (BOUNDARY-82).** Exact small checked step: at the whole BAL P=AC class (every A/C-only balanced cyclic word of length `h=2w`, `P=AC`, `p=2`, `delta_A=delta_C=0`), the four mixed start/end pair sets `Q_startA={AA,AC}`, `Q_startC={CA,CC}`, `Q_endA={AA,CA}`, `Q_endC={AC,CC}` collapse pointwise to the single-letter A/C window count (up to the trivial 1-position shift for end-sets). Their pair-meter deltas are identically zero on the whole class: `delta_{Q_startA}=delta_{Q_startC}=delta_{Q_endA}=delta_{Q_endC}=p*w-1*h=0`, independent of `r,t` and of the balanced placement. Therefore the delta-precision Bernstein certificate is undefined (`eps_D=|delta_Q|/(3*h^2)=0`) for all four, and the route-A Lemma-CMB certificate (which has nonzero precision `eps_A=f_Q/(3*h^2)=1/(6*h)` because `f_Q=w=h/2`) targets the class-constant mean `f_Q/h=1/2` and carries no information about `r` (it cannot distinguish any two fixed-`(h,r)` BAL P=AC classes). This is a whole-class fail-closed obstruction for these four mixed pair-meter forms as `r`-meters. No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary81-506.md](bal-pairmeter-boundary81-506.md) closed the six natural singleton/pair-combination route-A and delta-precision Bernstein certificate forms on `{AA,AC,CA,CC}` (AA,CC,AA+CC,AC,CA,AC+CA) on the boundary80 union-fail witness `W_{1,066,548,1,064,973}`. It left mixed pair sets beyond those listed (e.g. `{AA,AC}`) unchecked. This note checks the four natural mixed start/end letter-collapsing pair sets. No closure claim.

## 1. Sources

- [bal-pairmeter-boundary81-506.md](bal-pairmeter-boundary81-506.md) (complementary AA/CC obstruction; remaining-gap recommendation).
- [bal-pairmeter-boundary80-506.md](bal-pairmeter-boundary80-506.md) (union-fail witness `W`).
- [bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (Lemma CMB / route-A and delta-precision Bernstein shape).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM, BAL witness, delta definition).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM/CMB notation [imported]. Fix `P=AC`, `p=2`, so `n_{AA}=n_{CC}=0`, `n_{AC}=n_{CA}=1`. For a pair set `Q`, `f_Q := sum_{q in Q} f_q`, `n_Q := sum_{q in Q} n_q`, `delta_Q := p*f_Q - n_Q*h = sum_{q in Q} delta_q` (Lemma PM(3) linearity).

Let `S` be any BAL P=AC word of length `h=2w` (A/C-only, balanced: `f_A=f_C=w`), with `r = f_{AC}=f_{CA}` and `t = f_{AA}=f_{CC}=w-r`, `0 <= r <= w-1`. This is the whole fixed-`h` BAL P=AC class (Lemma BAL-PAC-EXH, imported from boundary32/81 chain).

Define the four mixed start/end pair sets

- `Q_startA := {AA,AC}` (first letter A),
- `Q_startC := {CA,CC}` (first letter C),
- `Q_endA   := {AA,CA}` (second letter A),
- `Q_endC   := {AC,CC}` (second letter C).

For a window start `s` and window length `m`, write `A_m(S,s) := |{j in [s,s+m-1] : S_j = A}|` and `C_m(S,s)=m-A_m(S,s)` for the A/C-only word `S` (indices mod `h`).

## 3. Mixed start/end collapse and signal-dead obstruction

**Proposition B82 (whole-class start/end collapse; fail-closed as r-meters).** [algebraic identities + pointwise window-count identity; finite checks on explicit witnesses]

Let `S` be any BAL P=AC word of length `h=2w`.

1. *Pair-count identities (whole class).* `f_{Q_startA}=f_{AA}+f_{AC}=f_A=w`, `f_{Q_startC}=f_{CA}+f_{CC}=f_C=w`, `f_{Q_endA}=f_{AA}+f_{CA}=w`, `f_{Q_endC}=f_{AC}+f_{CC}=w`. All four are independent of `r`.

2. *Delta identities (whole class).* `delta_{Q_startA}=p*w - 1*h = 0`, `delta_{Q_startC}=p*w - 1*h = 0`, `delta_{Q_endA}=p*w - 1*h = 0`, `delta_{Q_endC}=p*w - 1*h = 0`.

3. *Window-count collapse (pointwise, A/C-only).* For every start `s` and `m>=1`,
   `cnt_{Q_startA}(S,s,m) = A_m(S,s)`,
   `cnt_{Q_startC}(S,s,m) = C_m(S,s)`,
   `cnt_{Q_endA}(S,s,m) = A_m(S,s+1)`,
   `cnt_{Q_endC}(S,s,m) = C_m(S,s+1)`.
   In particular the spatial variances are the single-letter A/C window variances (the end-sets shifted by 1, hence same variance over the cyclic word).

4. *Fail-closed as r-meters (whole class).* The delta-precision Bernstein certificate has `eps_D(Q)=|delta_Q|/(3*h^2)=0` for all four, hence is undefined / infinitely loose. The route-A Lemma-CMB certificate has nonzero precision `eps_A(Q)=f_Q/(3*h^2)=w/(3*h^2)=1/(6*h)`, but its target mean is `f_Q/h=1/2` for every BAL P=AC word regardless of `r,t` or placement; therefore it cannot distinguish any two fixed-`(h,r)` BAL P=AC classes and is fail-closed as an `r`-meter. (It is exactly the dead single-letter A/C meter obstruction of Lemma PM / BAL in [bal-meter-506.md](bal-meter-506.md), seen through pair-start/end aggregation.)

*Proof.* (1) On an A/C-only cyclic word, every position whose first letter is `A` contributes exactly one of `AA,AC`, and conversely; likewise for the other three sets (end-sets use the second letter). Summing over all `h` positions gives `f_{Q_startA}=f_A=w` etc. (2) Substitute (1) and `n_{Q_startA}=n_{AA}+n_{AC}=1`, `h=2w`, `p=2`. (3) The same pointwise partition holds inside any length-`m` window: each window position `j` contributes 1 to `cnt_{Q_startA}` iff `S_j==A`, and contributes 1 to `cnt_{Q_endA}` iff `S_{j+1}==A`. (4) `eps_D=0` is immediate from (2). For route-A, (1) gives the same `f_Q` and (3) gives the same statistic distribution up to the class-constant mean `1/2` for every `r`; in particular no route-A bound on `Z_{Q_startA}` can separate `r` from `r' != r`. QED.

## 4. Explicit witness sanity check (boundary80/81 point)

At the boundary80/81 witness `W_{1,066,548,1,064,973}` (`L=1000,m=998,h=2,133,096,w=1,066,548,r=1,064,973,t=1,575`) and at the comparison point `r=1,064,972`:

- `f_{Q_startA}=f_{Q_startC}=f_{Q_endA}=f_{Q_endC}=1,066,548=h/2` in both words.
- `delta=0` for all four in both words.
- The pointwise window identities of Proposition B82(3) hold for every start `s` (checked directly on `W`).
- The route-A mean is `1/2` for both `r=1,064,973` and `r=1,064,972` (no separation), while the boundary81/80 pair meters do change with `r`.

## 5. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No lower bound or impossibility for any statistic or algorithm beyond these four mixed pair-indicator route-A/delta-precision Bernstein certificate forms as `r`-meters on the BAL P=AC class.
- No claim about mixed pair sets not collapsing to a single-letter count (e.g. three-pair sets such as `{AA,AC,CC}`), other window choices, other concentration inequalities, non-pair statistics, or different channels.
- No claim about non-A/C-only words (outside BAL P=AC), different run words `P != AC`, larger alphabets, `L=2`, other noise rates, or other `h`.
- No Lean proof.

## 6. Verifier

[verify_506_bal_pairmeter_boundary82.py](verify_506_bal_pairmeter_boundary82.py) (stdlib, `python3 -I`). It checks: [A] constants; [B] whole-word pair/letter/delta identities for representative BAL words; [C] pointwise window-count collapse on the explicit witness `W_{1,066,548,1,064,973}` and comparison words; [D] small exhaustive balanced A/C gap-vector family (all four delta identities and start-A window identity); [E] `f_Q`/mean constant across different `r` at fixed `h` and the `eps_D==0` / route-A-no-separation obstruction; [L] local links and the no-closure marker.

## 7. Ledger

- Question: pick one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary81 left mixed pair sets such as `{AA,AC}` unchecked); give an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: on the whole BAL P=AC class (`h=2w`, A/C-only, balanced) the four mixed start/end pair sets `{AA,AC}`, `{CA,CC}`, `{AA,CA}`, `{AC,CC}` collapse pointwise to the A/C single-letter window count (end-sets shifted by 1), have `delta_Q = p*w-h = 0` identically, and are fail-closed as `r`-meters: delta-precision Bernstein is undefined (`eps_D=0`) and route-A targets the class-constant mean `1/2` independent of `r`.
- Epistemic class: algebraic identity / pointwise window-count identity on the whole stated class, with finite exhaustive small-family checks and explicit-witness direct checks.
- Assumptions: scope lock of #506 M2; imported Lemma PM delta/count identities and BAL P=AC exhaustion.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary82.py`.
- Failed approaches: none new; this is a structural obstruction packet over the mixed start/end pair sets named as a remaining gap by boundary81.
- Recommended next packet: on the same union-fail witness/class, test a mixed pair set that does NOT collapse to a single-letter count (e.g. a three-pair set such as `{AA,AC,CC}` or another non-start/end-complete combination) under route-A / delta-precision Bernstein, and give either an exact certified subclass or an explicit fail-closed obstruction with constants; do not claim closure.
- Branch and commit: branch `506-s51-bal-pairmeter-boundary82-20270102`, commit `research: BAL pair-meter boundary82 (#506 M2)`.
