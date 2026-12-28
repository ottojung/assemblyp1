# Independent audit: two-meter-506 (weighted multi-run meter, #506 M2)

**Target (audited).** `origin/research/506-s51-twometer-20261228` @
`f02fb23e0700ed053efb315195d3a4a7ea9d92ff`
(`research: make TWO weighted-meter cost argument explicit (#506)`).
Audited note: `docs/research/two-meter-506.md`. Verifier:
`docs/research/verify_506_two_meter.py` (committed on the target branch;
identical to `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/twometer506/docs/research/verify_506_two_meter.py`).

**Scope lock (read).** `docs/research/joint-input-linear-goal-506.md`:
exactly epsilon=1/20 symmetric substitution, primitive circular singleton
own-length L-spectrum fibre truths of unknown length `h >= L >= 2`,
branching permitted, `n` iid uniform-start oriented reads of common length
`L`, estimator receives neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only M2 at epsilon=1/20. No other noise rates, no M2 closure claim.

## Checklist

1. **Mathematical correctness (formula/statistic, observed/read form,
   condition, epsilon=1/20 model).** The WM(1) winding identity is correct
   algebra: with `f_b = F_b^{all} + sum_j n_{j,b} w_j` and
   `h = C + sum_j p_j w_j`, `v_0 h + sum_b v_b f_b = D_v + sum_j A_{v,j} w_j`.
   WM(2) mean/WM(5) margin algebra is correct for the raw observed-letter
   indicator statistic `M(b,Y)=1_{Y==b}` once the epsilon=1/20 channel
   constants are used (`P(Y==b|X==b)=19/20`, `P(Y==b|X!=b)=1/60`,
   `K-q0=14/15`). WM(4) common-period cancellation is correct: inside a long
   match and `L'` a multiple of `p_j`, every phase appears equally, giving
   `S_{v,s}=sum_b v_b n_{j,b}/p_j=-v_0`; the bad-window `Vsp` bound is the
   stated crude split. The TWO algebraic solution space and D_v values are
   correct (`D_{C-G}=f_C-f_G=-20`, `D_C-T=-6`, `D_A=h-f_A-3f_T=8`).
   The O-TWO-LCM lcm/phase-fluctuation obstruction is correctly stated as an
   obstruction to WM(4)'s common-multiple cancellation (not an absolute
   impossibility claim). O-TWO-BAL is the correct J>=2 analogue.

2. **Cost O(L) per read / O(nL) total.** Justified for the fixed-weight
   statistic: one pass over `L'<=L` observed positions accumulates
   `S_Y=sum_c v_{Y[c]}` (O(L) word-RAM, O(1) extra words beyond the read),
   then average and constant-time reciprocal give O(nL) for n>=1 including
   preprocessing/output. The note correctly excludes the cost of
   finding/certifying a valid `v` from `G_S`.

3. **Verifier.** `python3 -I docs/research/verify_506_two_meter.py` passes
   (`OK: 1572 checks passed (blocks A-F,L)` after R-TWMA-1/4 repair; target
   version passed 1571 checks before repair). `--mutate` is non-vacuous:
   6/6 mutations caught (`WM(1) wrong identity`, `WM(2) wrong K-q0`,
   `WM(4) wrong cancellation`, `WM-COST exponent threshold`,
   `TWO D_C-G wrong`, `LCM wrong`). Verifier uses exact integer/Fraction
   arithmetic and fixed-seed construction; no floating point in assertions.
   Channel-enumeration sanity added for WM(2) (R-TWMA-4).

4. **Scope/claims.** No XREP-RM/M2 closure claim. The note states "No
   closure of the TWO witness..." and "no M2 closure claim" in status/§5/§7.
   Obstructions are labeled as obstructions/conditional lemmas, not closure.

5. **Docs check.** `python3 scripts/check-research-docs.py` passes (see
   evidence).

## Repairs

- **R-TWMA-1 (major, model/constants).** The target note/verifier used
  `K=29/48`, `q0=19/144`, `K-q0=17/36` and `rho=1+59/3136`, which do not
  correspond to the epsilon=1/20 symmetric substitution model locked by
  #506 M2 (correct raw-indicator constants are `K=19/20`, `q0=1/60`,
  `K-q0=14/15`; Lemma S inverse-estimator rho is `3307/3136`). The
  observed/read form (`add v_{Y[c]}`) and WM(3) indicator-vector argument
  indicated the intended statistic is the raw observed-letter indicator
  `M(b,Y)=1_{Y==b}`. Repaired note and verifier to use the raw-indicator
  statistic with correct epsilon=1/20 constants; removed the wrong rho and
  the misleading Lemma-S citation for the raw-indicator mean.
- **R-TWMA-2 (low, citation).** "Witness TWO" was attributed to
  `medium-and-dominant-runs-506.md §7` as if that note contained this
  concrete witness; §7/ledger names the TWO obstruction class but not this
  concrete string. Rephrased to attribute the obstruction class to that note
  and state the concrete witness is constructed/checked here.
- **R-TWMA-3 (low, proof clarity).** WM(3) now states explicitly that
  `sum_b v_b M(b,Y[c]) = v_{Y[c]}` for the one-hot indicator and uses the
  `max_b v_b^2 <= Vsig(v)` bound; removed the incorrect `(rho-1)Vsig(v)`
  parenthetical tied to the inverse-estimator rho.
- **R-TWMA-4 (low, verifier non-vacuity).** Added an explicit exact
  epsilon=1/20 channel enumeration check for WM(2) (raw-indicator outcomes,
  tiny fixed case) alongside the algebraic averaging identity.

## Verdict

**PASS with repairs R-TWMA-1..R-TWMA-4 applied in this audit commit.**

The weighted-meter algebra/cancellation/TWO witness/lcm obstruction are
mathematically sound after the constant/model repair. The result remains a
conditional lemma/obstruction note only: no TWO closure, no certifiable
nonzero `D_v`/`Nbad` bound from `G_S` alone, no XREP-RM row change, no M2
closure.

## Evidence

- `python3 -I docs/research/verify_506_two_meter.py` -> `OK: 1572 checks passed (blocks A-F,L)`.
- `python3 -I docs/research/verify_506_two_meter.py --mutate` -> `MUTATION: 6/6 caught` (exit 1 by design).
- `python3 scripts/check-research-docs.py` -> `OK: 27 research docs checked`.

## Ledger

- Question: independent audit of `two-meter-506.md` / `verify_506_two_meter.py` on target branch f02fb23e.
- Result: PASS with repairs R-TWMA-1..R-TWMA-4 (wrong epsilon=1/20 constants/model citation; citation/proof-clarity/non-vacuity fixes).
- Epistemic class: audit + finite exact verifier rerun + small repair; no M2 closure claim.
- Assumptions: #506 M2 scope lock; cited medium/periodic-run notes as imported context.
- Evidence: verifier OK/mutate 6/6; docs check OK.
- Failed approaches: none (audit/repair packet).
- Recommended next packet: (per note) certify a nonzero `D_v`/`Nbad` bound for the TWO shape from G_S alone under explicit hypotheses, or a common-multiple-free statistic for lcm-large two-class cases; both below M2 closure.
