# BAL pair-meter boundary 33: complete 2-pair delta classification on the whole BAL P=AC class; mixed homo+common pairs are delta-obstructed (#506 M2, epsilon=1/20)

**Status.** Exact small checked step (complete 2-pair delta/route-admissibility classification on the whole BAL P=AC class, plus an explicit fail-closed obstruction for the four mixed homo+common 2-pair channels). No closure claim for milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of common length L, the estimator receives neither h nor B, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. Only the M2 BAL pair-meter budget question below is in scope.

"BAL" here means the balanced-letter dominant-run single-letter-obstructed family in the XREP-RM sense ([bal-meter-506.md](bal-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)): `P=AC`, `p=2`, `delta_A=delta_C=0`.

## 0. Question

[bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) proves P=AC alphabet exhaustion (the whole BAL P=AC class is A/C-only with `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `h=2w`) and gives singleton CA route-D exact boundary, recommending next "an exact boundary for a mixed-pair channel (e.g. {AA,AC}) on the whole BAL P=AC class with explicit constants" or a tighter V control. This note takes the first branch and resolves it as a fail-closed obstruction at the delta/mean level: every mixed homo+common 2-pair channel on the whole BAL P=AC class has `delta_Q=0` and `n_Q!=0`, so Lemma PM route A and route D are both fail-closed for that channel. The note also records the complete 2-pair delta classification on the whole class (the two non-mixed 2-pairs are exactly the already-certified AA+CC and AC+CA channels). This is an obstruction/classification, not a closure of BAL.

## 1. Sources

- [bal-pairmeter-boundary32-506.md](bal-pairmeter-boundary32-506.md) (whole BAL P=AC class / alphabet exhaustion; CA boundary).
- [bal-pairmeter-boundary30-506.md](bal-pairmeter-boundary30-506.md) (AC+CA combined route-D).
- [bal-pairmeter-boundary29-506.md](bal-pairmeter-boundary29-506.md) (AA+CC combined route-D).
- [bal-pairmeter-routeD-exact-boundary-506.md](bal-pairmeter-routeD-exact-boundary-506.md) (single-AA route-D).
- [bal-pairmeter-boundary31-506.md](bal-pairmeter-boundary31-506.md) (singleton AC route-D).
- [bal-meter-506.md](bal-meter-506.md) (Lemma PM: route A requires `n_Q==0` and positive count; route D requires `delta_Q != 0` and spatial condition).
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 2. Setup

Use Lemma PM notation [imported]. Fix `P=AC`, `p=2`. Let `S` be any BAL P=AC circular word of length `h=2w>=4`, `1<=t<=w-1`, with `f_AA=f_CC=t`, `f_AC=f_CA=w-t`, `n_AA=n_CC=0`, `n_AC=n_CA=1` (Lemma BAL-PAC-EXH, [imported from boundary32]).

For a pair multiset/channel `Q` (a set of ordered pairs), write

`f_Q := sum_{q in Q} f_q`, `n_Q := sum_{q in Q} n_q`, `delta_Q := p*f_Q - n_Q*h`.

Lemma PM [imported] gives `E[Z_Q|S] = f_Q/h` and the route conditions: route A needs `n_Q==0` (and the absent-pair/spatial side as in PM(5)); route D needs `delta_Q != 0` and the PM(6) spatial/margin hypotheses. In particular `delta_Q==0` means `f_Q/h = n_Q/p`, i.e. the Z_Q mean is identical to the pure periodic `(AC)^w` mean for the same channel, so no mean-separation Bernstein certificate of the PM route-A/route-D form exists for `Q`.

## 3. Complete 2-pair delta classification (whole BAL P=AC class)

**Proposition BAL-PAC-2PAIR (complete 2-pair delta/route-admissibility classification).** [proved] On every BAL P=AC word as above (`t>=1`), the six 2-pair channels have:

| Q | f_Q | n_Q | delta_Q = p*f_Q-n_Q*h | PM route status |
|---|---:|---:|---:|---|
| {AA,CC} | 2t | 0 | 4t != 0 | route A candidate (`n_Q==0`); route D also has delta!=0 but n_Q==0 gives route-A form (certified boundary: boundary29) |
| {AC,CA} | h-2t | 2 | -4t != 0 | route D only (`n_Q!=0`); (certified boundary: boundary30) |
| {AA,AC} | w | 1 | 0 | FAIL-CLOSED (delta=0, n_Q!=0) |
| {AA,CA} | w | 1 | 0 | FAIL-CLOSED (delta=0, n_Q!=0) |
| {CC,AC} | w | 1 | 0 | FAIL-CLOSED (delta=0, n_Q!=0) |
| {CC,CA} | w | 1 | 0 | FAIL-CLOSED (delta=0, n_Q!=0) |

*Proof.* Direct substitution using `h=2w,p=2`:
- {AA,CC}: `f= t+t=2t`, `n=0+0=0`, `delta=2*2t - 0*h = 4t`.
- {AC,CA}: `f=(w-t)+(w-t)=h-2t`, `n=1+1=2`, `delta=2*(h-2t)-2*h = -4t`.
- {AA,AC}: `f=t+(w-t)=w`, `n=0+1=1`, `delta=2*w - 1*h = h-h = 0`.
- {AA,CA}: symmetric to {AA,AC} by C<->A in the ordered-pair labels: `f=t+(w-t)=w`, `n=0+1=1`, `delta=0`.
- {CC,AC}: symmetric to {AA,CA} by A<->C in the word: `f=t+(w-t)=w`, `n=1`, `delta=0`.
- {CC,CA}: symmetric to {AA,AC}: `f=w`, `n=1`, `delta=0`.

For the four mixed channels `delta_Q==0` and `n_Q==1!=0`, so route A is inapplicable (`n_Q!=0`) and route D is inapplicable (`delta_Q==0`, equivalently the PM(6) precision target `|delta_Q|/(3h^2)` is zero and the mean is the pure-periodic mean `f_Q/h=n_Q/p=1/2`). QED.

## 4. Fail-closed obstruction (mixed 2-pair channels)

**Corollary MIXED-2PAIR-OBSTR (delta obstruction).** [proved] For every BAL P=AC word (`h=2w>=4`, `t>=1`) and every mixed homo+common 2-pair channel `Q in {{AA,AC},{AA,CA},{CC,AC},{CC,CA}}`:

1. `E[Z_Q | S] = f_Q/h = 1/2`, which equals the pure-periodic `(AC)^w` mean for the same `Q` (since `n_Q/p=1/2`).
2. `delta_Q = 0` and `n_Q = 1 != 0`.
3. Therefore Lemma PM route A fails (needs `n_Q==0`) and Lemma PM route D fails (needs `delta_Q != 0`); no PM mean-based Bernstein certificate of either route exists for `Q` on the whole BAL P=AC class.

This is a fail-closed obstruction for this certificate form (mean-based Lemma PM route A/D), not a claim that no other statistic can distinguish these words.

*Witness/constant.* The obstruction is parametric (all `h=2w>=4`, `1<=t<=w-1`). Concrete: `L=1000,p=2,m=998,h=10^7,t=3022` gives `f_{AA,AC}=5,000,000`, `n_{AA,AC}=1`, `delta_{AA,AC}=2*5,000,000-10^7=0`; while the non-mixed channels at the same point have `delta_{AA,CC}=12088` and `delta_{AC,CA}=-12088`.

## 5. Complementary 3-pair / 4-pair delta values (boundary context)

**Lemma BAL-PAC-34PAIR (3-pair and 4-pair deltas).** [proved] On the same class:

| Q | f_Q | n_Q | delta_Q |
|---|---:|---:|---:|
| {AA,CC,AC} | w+t | 1 | 2t |
| {AA,CC,CA} | w+t | 1 | 2t |
| {AA,AC,CA} | h-t | 2 | -2t |
| {CC,AC,CA} | h-t | 2 | -2t |
| {AA,CC,AC,CA} | h | 2 | 0 |

Thus the four 3-pair channels are delta-nonzero (route D candidates, `n_Q!=0`), while the full 4-pair channel is trivially delta-zero. This note does not certify any 3-pair Bernstein boundary.

*Proof.* Direct substitution (`h=2w,p=2`): e.g. {AA,CC,AC} has `f=t+t+(w-t)=w+t`, `n=0+0+1=1`, `delta=2*(w+t)-h=2t`; {AA,AC,CA} has `f=t+(w-t)+(w-t)=2w-t=h-t`, `n=0+1+1=2`, `delta=2*(h-t)-2h=-2t`; full set `f=h,n=2,delta=2h-2h=0`. QED.

## 6. What this does not show

- No closure of BAL, R_BAL, XREP-RM, or milestone 2.
- No claim that a non-mean statistic (higher moments, sign pattern, transition statistic, etc.) cannot use a mixed 2-pair channel.
- No certified Bernstein boundary for the delta-nonzero 3-pair channels (they are route-D candidates by delta/n_Q but need explicit V_Q control and budget).
- No claim about BAL families with a different run word `P` (P=AC alphabet exhaustion is used).
- No Lean proof.

## 7. Verifier

[verify_506_bal_pairmeter_boundary33.py](verify_506_bal_pairmeter_boundary33.py) (stdlib, `python3 -I`). It checks: [A] constants and finite singleton V2 evaluations for AA/CC/AC/CA and the mixed channels {AA,AC},{AA,CA},{CC,AC},{CC,CA} (confirming the channels are non-degenerate as read statistics, even though delta-obstructed); [B] whole-class BAL-PAC count identities and the complete 2-pair table (f_Q,n_Q,delta_Q) for sampled (w,t) including boundary cases; [C] the mixed 2-pair obstruction (`delta==0`, `n_Q!=0`, mean equals pure-periodic 1/2) and non-mixed 2-pair nonzero deltas; [D] 3-pair/4-pair delta table; [L] local links and the no-closure marker. `--mutate` makes one block fail and exits 1.

## 8. Ledger

- Question: give one concrete remaining BAL pair-meter gap/boundary not yet certified on optimal-noisy (boundary32 recommended a mixed-pair channel e.g. {AA,AC}); provide an exact certified subclass or fail-closed obstruction with explicit witness/constants (#506 M2).
- Result: on the whole BAL P=AC class (`h=2w,f_AA=f_CC=t,f_AC=f_CA=w-t`), the complete 2-pair delta classification is: {AA,CC} has `delta=4t,n=0` (route-A candidate, boundary29); {AC,CA} has `delta=-4t,n=2` (route-D, boundary30); the four mixed homo+common channels {AA,AC},{AA,CA},{CC,AC},{CC,CA} all have `f_Q=w,n_Q=1,delta_Q=0` and mean `1/2` equal to the pure-periodic mean, so Lemma PM route A and route D are both fail-closed for them (explicit witness `h=10^7,t=3022`: delta_{AA,AC}=0 while delta_{AA,CC}=12088). The 3-pair channels are delta-nonzero (`+/-2t`) and the full 4-pair is delta-zero.
- Epistemic class: proved algebraic identity/classification and finite numerical instantiation.
- Assumptions: scope lock of #506 M2; imported Lemma PM and boundary32 BAL-PAC-EXH.
- Evidence: this note, `python3 -I docs/research/verify_506_bal_pairmeter_boundary33.py`.
- Failed approaches: none (classification/obstruction note; no closure attempted).
- Recommended next packet: an exact Lemma-CMB route-D Bernstein boundary for one delta-nonzero 3-pair channel on the whole BAL P=AC class (e.g. {AA,CC,AC}, delta=2t, n_Q=1) with explicit V_Q spatial control and constants; or a proof that 3-pair channels inherit a usable V_Q bound from the existing singleton/pair controls.
