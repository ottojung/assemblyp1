# TWO weighted multi-run meter candidate in XREP-RM / BL-balanced residual (#506 M2, epsilon=1/20)

**Status.** One small exact candidate note + finite verifier. No closure claim for
milestone 2.

**Scope lock.** Exactly epsilon = 1/20 symmetric substitution, primitive circular
singleton own-length L-spectrum fibre truths of unknown length `h >= L >= 2`,
branching permitted, `n` iid uniform-start oriented reads of common length `L`,
the estimator receives neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output. This note gives only a candidate
meter for the TWO weighted multi-run residual case.

## 0. Question

In the XREP-RM / BL-balanced residual, TWO is the `J>=2`, no-absent-letter,
dominance-failing case (`R_meter`, specifically `R_TWO`): branch `m` has no
absent-letter/off-share route and branch `s` fails at worst-case estimates
([medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md),
[xreprm-remaining-506.md](xreprm-remaining-506.md),
[bl-balanced-meters-bal-two-506.md](bl-balanced-meters-bal-two-506.md)).
Handover priority 4 asks for a concrete TWO weighted multi-run meter candidate
(explicit formula, what it certifies, cost, what remains). No M2 closure claim.

## 1. Sources and notation

Imported notation ([two-meter-506.md](two-meter-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)):
`S` is the truth of unknown length `h>L`, with run classes `P_1,...,P_J`
(periods `p_j=|P_j|`, letter counts `n_{j,b}` in `P_j`, windings `w_j`).
`f_b` is the count of letter `b` in `S`, `C`/`F_b^{all}` are the winding-free
graph/layout totals, so `f_b = F_b^{all} + sum_j n_{j,b} w_j` and
`h = C + sum_j p_j w_j` (Lemma GI'/WM(1) source decomposition).
Noise model: observed indicator `M(b,Y[c]) = 1_{Y[c]==b}` under the exact 5%
symmetric channel, `q0=1/60`, `K=19/20`, `K-q0=14/15`.

A weight is `v=(v_0,v_A,v_C,v_G,v_T) in Z^5` with winding coefficients
`A_{v,j} := v_0 p_j + sum_b v_b n_{j,b}` and winding-invariant
`D_v := v_0 C + sum_b v_b F_b^{all} = v_0 h + sum_b v_b f_b - sum_j A_{v,j} w_j`.

## 2. Candidate (explicit formula)

Fix a nonzero integer weight `v` with `A_{v,j}=0` for all run classes `j`.
Choose a read window length `L'` with `1 <= L' <= L` and `L'` a common multiple
of `p_1,...,p_J` (candidate choice: `L' = m * lcm(p_1,...,p_J) <= L`, largest
such `m>=1`; for the TWO witness `lcm(1,3)=3`, take `L'=999`).

For one oriented read `Y` of length `L'` (a length-`L'` prefix of the observed
length-`L` read), define the weighted observed statistic
`Z_v(Y) := (1/L') * sum_{c=0}^{L'-1} sum_{b in {A,C,G,T}} v_b * 1_{Y[c]==b}`.
For `n` iid reads `Y^(1),...,Y^(n)`, let `Z_v^ := (1/n) sum_{i=1}^{n} Z_v(Y^(i))`.

The candidate length estimator is the reciprocal meter
`h^(v) := D_v / ( ((Z_v^ - q0 * sum_b v_b) / (K-q0)) + v_0 )`,
with the convention that the branch is unusable if the denominator is 0 (this is
excluded on the certified event below because `D_v!=0`).

Concrete TWO candidate weight (simplest nonzero `v_0=0` solution for the TWO
equations `v_0+v_A=0`, `3v_0+v_C+v_G+v_T=0`):
`v* := (v_0,v_A,v_C,v_G,v_T) = (0,0,1,-1,0)`, so
`Z_{v*}(Y) = (1/L') * sum_{c=0}^{L'-1} (1_{Y[c]==C} - 1_{Y[c]==G})`.

## 3. What this certifies (conditional)

**Proposition (TWO weighted multi-run meter candidate, conditional).**
Assume `A_{v,j}=0` for all `j`, `D_v != 0`, `L'` is a common multiple of all
`p_j`, and the spatial/variance side condition
`L' * Vsp(v,S,L') <= D_v^2 * Vsig(v)` holds, where
`Vsig(v) := (sum_b |v_b|)^2` and
`Vsp(v,S,L') := (1/h) sum_{s=0}^{h-1} (S_{v,s} - sum_b v_b f_b/h)^2`,
`S_{v,s} := (1/L') sum_{c=0}^{L'-1} sum_b v_b 1_{S[s+c]==b}`.
Then `E Z_v = q0*sum_b v_b + (K-q0)*(D_v - v_0 h)/h` (Lemma WM(1)-(2)), and on
the concentration event
`|Z_v^ - E Z_v| <= |K-q0|*|D_v|/(3*h^2)` one has
`|h^(v) - h| <= 4*|v_0|*p_max/11 < p_max/2` whenever `|v_0|*p_max < h/4`;
in particular for `v*` (`v_0=0`) this gives `h^(v*) = h` on that event.

*Proof status.* Algebraic identity and reciprocal-margin shape are imported from
[two-meter-506.md](two-meter-506.md) Lemma WM / Proposition WM-COST; the finite
TWO witness check is in the verifier below. This is a candidate certificate, not
an unconditional XREP-RM branch.

## 4. Cost (under the hypotheses)

- Per read: one pass over `L' <= L` positions, `O(L)` word-RAM time, `O(1)`
  extra words.
- `n` iid reads: `O(nL)` total worst-case word-RAM time including output.
- Read count shape (Bernstein, conditional on the hypotheses above): sufficient
  `n = O(Vsig(v) * H^4 / L)` for fixed confidence at scale `H>=h`
  (Proposition WM-COST shape in [two-meter-506.md](two-meter-506.md)); no
  concrete certified constant is claimed here for M2.

## 5. Concrete TWO witness (exact finite check)

TWO witness ([medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) §7,
[two-meter-506.md](two-meter-506.md) §3): `L=1000`, `h=6000`,
`S = A^4500 + R1 + (CGT)^400 + R2`, `|R1|=|R2|=150`, `Random(50657)`,
`J=2`, `p_1=1`, `p_2=3`, `L'=999`.
Letter counts `(f_A,f_C,f_G,f_T)=(4561,471,491,477)`.
For `v*=(0,0,1,-1,0)`: `A_{v*,1}=A_{v*,2}=0`, `D_{v*}=f_C-f_G=-20`,
`Vsig(v*)=4`, `Nbad_geom = Nbad = 2295` of 6000 starts, and
`L'*Vsp(v*,S,L') = 963223/29970000 <= 1600 = D_{v*}^2 * Vsig(v*)` (passes WM(5)).

This confirms the candidate is algebraically/numerically available on the TWO
witness only; it does not certify the witness inside XREP-RM.

## 6. What remains (obstructions; no closure)

- Certify `D_v != 0` and the `Nbad`/`Vsp` condition from `G_S` alone in
  worst-case `O(nL)` (layout-sensitive: [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md), O-WMC-LAYOUT).
- Choose `v` (and `L'`) from graph/read data before knowing windings; `D_v` is
  winding-invariant but its nonzero/certifiable status is not an algorithmic
  certificate here.
- Handle balanced-invariant cases where every winding-invariant `v` has `D_v=0`
  (O-TWO-BAL), and large-lcm cases where no admissible common multiple `L'<=L`
  exists (O-TWO-LCM) ([two-meter-506.md](two-meter-506.md)).
- Extend beyond this witness to all `R_TWO` / BL-balanced residual cases; no
  XREP-RM branch, no family-size/count change, no M2 closure claim.

## 7. Verifier

[verify_506_two_weighted_multirun_meter_candidate.py](verify_506_two_weighted_multirun_meter_candidate.py) (standard library, `python3 -I`).
Checks: [A] WM(1) winding identity on random decompositions, [B] TWO witness
(`A_{v*,j}=0`, `D_{v*}`, `Nbad`, `L'*Vsp`, WM(5) for `v*`), [C] candidate
reciprocal estimator recovers `h` on the exact-mean event / fails when `D_v=0`,
[L] local links. `--mutate` makes one block fail and exits 1.

## 8. Ledger

- Question: HANDOVER priority 4 (M2, epsilon=1/20) — concrete TWO weighted
  multi-run meter candidate in XREP-RM / BL-balanced residual.
- Result: explicit candidate `Z_{v*}` / `h^(v*)` with formula, conditional
  certificate, `O(nL)`-time / `O(Vsig*H^4/L)`-reads cost shape, TWO witness
  numbers, and exact remaining obstructions.
- Epistemic class: proved algebraic identities (imported) + exact finite witness
  check; conditional candidate only.
- Assumptions: scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  imported WM/XREP-RM/TWO sources cited above.
- Evidence: this note; verifier command below.
- Failed approaches: no closure attempted; lcm/balanced-invariant/layout
  obstructions recorded.
- Recommended next packet: a `G_S`-computable certification of `D_v!=0` and
  `Nbad/Vsp` (or an impossibility witness) for winding-invariant weights on
  `R_TWO`.
