# Independent audit: HIGH-P route-D certified subclass note/verifier `eb0bed603` (#506, M2, audit-first)

**Date:** 2026-12-31
**Audit target:** commit `eb0bed6039b50e7eca2435d25cd426a3a1c2c84d`
(`docs/research/highp-routeD-certified-subclass-506.md`,
`docs/research/verify_506_highp_routeD_certified_subclass.py`) in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_highp_followup_506`
(branch `research/506-s51-bl-balanced-highp-followup-20261231`, based on
`origin/optimal-noisy`).
**Audit branch/worktree:** `research/506-s51-highp-routeD-audit-20261231` in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_highp_followup_audit_506`
(based on `origin/optimal-noisy`).
**Scope lock (audited against):** exactly `epsilon = 1/20` symmetric
substitution, primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`, branching permitted, `n` iid
uniform-start oriented reads of common length `L`, estimator receives
neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. No M2 closure claim.

## 0. Verdict

**PASS (no repairs needed).** The note states one explicit HIGH-P
route-D certified subclass `HP_D(Delta,Vmax)` with fixed parameters and
an explicit cost bound `Bbound(Delta,Vmax)`, gives a concrete HIGH-P
witness membership/cost row, and records the complementary balanced
`delta_q == 0` pair-meter obstruction boundary. The claims checked are
arithmetically correct, the scope is locked to `epsilon = 1/20`, and the
note makes no M2 closure, no family-size, no XREP-RM/c_RM, and no
Lean-proof claim. The target verifier passes (`OK: 71 checks passed (5
blocks: A B C D E)`) and its `--mutate` mode catches all 5 blocks
(exit 0 under the verifier's own convention). Non-blocking observations
are in section 4.

## 1. Checks run

- `python3 -I docs/research/verify_506_highp_routeD_certified_subclass.py`
  (in source worktree) -> `OK: 71 checks passed (5 blocks: A B C D E)`, exit 0.
- `python3 -I docs/research/verify_506_highp_routeD_certified_subclass.py --mutate`
  (in source worktree) -> `MUTATION OK: caught 5/5 blocks: A B C D E`, exit 0.
- `python3 scripts/check-research-docs.py` (in source worktree) ->
  `research documentation integrity checks passed`.
- Independent recomputation (Python, standard library, importing the
  existing `verify_506_highp_witness.make_highp` construction) confirmed:
  `h=5100, p=300, m=900`, `P` primitive; `AA: f=313,n=16,delta=12300,V=0.00015226619391402044`;
  `CC: f=347,n=29,delta=-43800,V=0.00018003670952767423`;
  `GC: f=328,n=19,delta=1500,V=1.9730189243453772e-05`;
  `B_D(CC)=244896`; budget `c_B*h^4/L = 12886097.142857144`; all table
  rows and budget comparisons match; the pure-periodic
  `S_pure = P^17` (length `h`) has `delta_q == 0` for all 16 pairs and
  every pair present in the run word.

## 2. Claim / scope / cost audit

### 2.1 Scope and non-claims
- Scope lock is stated in full (epsilon 1/20, primitive circular singleton
  own-length L-spectrum fibre, unknown `h >= L >= 2`, branching, n iid
  uniform-start oriented reads of common length L, estimator receives
  neither h nor B, target `N_A <= C N*` uniformly in `B >= L`,
  `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`). (check)
- Explicit non-claims: "No M2 closure claim" in status/scope; section 5
  disclaims closure of the high-period class, closure of M2, new XREP-RM
  branch / change to `c_RM`, fixed-shape-only instantiation, C_506
  membership only for the named witness, no Lean proof, no family-size
  estimate, no claim about periods above `L/2`. (check)
- No other noise rate, no fixed-L extension, no known-length-only
  algorithm, no heterogeneous read lengths. (check)

### 2.2 Fixed parameters and margin
- `L=1000, h=5100, p=300, m=p*floor((L-1)/p)=900, tau+=floor((L-1)/2)=499`
  are arithmetically correct. (check)
- `p_R(L)=249 < p <= tau+` and `p <= h/4` (`300 <= 1275`) hold. (check)
- `c_B*h^4/L = 12886097.142857144` for `c_B=1/52500`. (check)
- Route-D margin (Lemma PM(6), `p <= h/4` branch): `|h^ - h| <= 4p/11 = 1200/11 < p/2 = 150`, so rounding recovers `w` and output length is `h`. (check)

### 2.3 Definition and proposition
- `HP_D(Delta,Vmax)` is a well-formed sufficient-condition subclass: C_506
  member, high-threshold `J=1` unique run class of period `p=300`, and a
  witnessing contiguous pair with `|delta_q|>=Delta`, `V_q<=Vmax`,
  `m*V_q<=delta_q^2`. (check)
- Proposition cites Lemma PM(6) ([bal-meter-506.md](bal-meter-506.md),
  audited PASS with repair R-BALM-1) for route-D applicability/margin and
  the Bernstein cost form. Hypotheses match: `J=1`, `delta_q != 0`,
  `p <= h/4`, `m*V_q <= delta_q^2`. (check)
- Cost formula: `B_D(q,S)=ceil((54*rho^2*h^4/(m*delta_q(S)^2) + 18*V_q(S)*h^4/delta_q(S)^2 + 2*(R^2+1)*h^2/|delta_q(S)|) * ln(8192))`,
  `rho=3307/3136`, `R=59/56`, is the Bernstein reduction used in
  [bal-highp-506.md](bal-highp-506.md) / `verify_506_bal_highp.py`
  (variance `3*rho^2/m + V_q`, precision `|delta_q|/(3h^2)`, range bound
  `R^2+1` as in the established in-repo convention). (check)
- `Bbound(Delta,Vmax)` monotone upper bound by replacing `|delta_q|` with
  `Delta` and `V_q` with `Vmax` is algebraically sound (all terms
  nonincreasing in `|delta_q|`, nondecreasing in `V_q`). (check)

### 2.4 Table / witness / obstruction
- Table rows (all seven) and budget comparisons independently recomputed;
  match exactly. (check)
- Concrete HIGH-P witness (`random.Random(50642)`, `L=1000,h=5100,p=300`)
  is the established witness ([highp-witness-506.md](highp-witness-506.md));
  `CC` row (`f_CC=347, n_CC=29, delta_CC=-43800, V_CC=0.00018003670952767423`,
  `m*V_CC <= delta_CC^2`, `B_D(CC)=244896`) confirmed. (check)
- Balanced complement `HP_bal` obstruction is stated at the right level:
  route D obstructed (no nonzero signal) and route A obstructed for every
  pair present in the run word; if every pair present, no pair route
  applies. No `HP_bal ∩ C_506(L)` member is constructed and non-existence
  is not claimed. (check)
- Synthetic pure-periodic check: `S_pure = P^17` has exact period 300,
  `delta_q == 0` for all 16 pairs and every pair present; verifier/note
  correctly do not claim `S_pure` is in `C_506(L)`. (check)

## 3. Verifier audit

- `verify_506_highp_routeD_certified_subclass.py` is standard-library only,
  runs with `python3 -I`, imports only local `verify_506_periodic_run_counts`
  and `verify_506_highp_witness`. (check)
- Blocks: [A] fixed parameters/margins; [B] `Bbound` table/monotonicity and
  budget comparisons; [C] HIGH-P witness classification/membership/pair
  stats/exact `B_D(CC)`/membership in `HP_D`; [D] synthetic pure-periodic
  balanced obstruction (all `delta_q==0`, all pairs present, pure-periodic
  identity); [E] local link targets including note/verifier/self-links.
  (check)
- Mutation mode: forces one failing condition per block and exits 0 only
  when all 5 blocks are caught (exits 1 on miss). Observed:
  `MUTATION OK: caught 5/5 blocks: A B C D E`, exit 0. (check)
- The verifier's cost formula matches the note and the established
  `verify_506_bal_highp.py` formula. (check)

## 4. Non-blocking observations

1. The note's "B_D(CC)=244896 <= 12,886,097.14" uses a rounded budget
   display; the inequality is conservative and the verifier compares
   against the exact `float(c_B*h^4/L)`. No repair needed.
2. The range bound uses the established in-repo `R^2+1` convention (safe
   overbound; consistent with bal-meter/bal-highp). No repair needed.
3. The synthetic balanced obstruction is on a pure-periodic word not
   claimed to be in `C_506(L)`; this is correctly disclosed and is
   sufficient for the stated "pair-meter obstruction boundary" claim.
4. `Bbound` is a sufficient cost upper bound for the subclass definition;
   the note correctly does not claim necessity.

## 5. Conclusion

The audited commit is mathematically defensible at its stated scope: it
records one explicit HIGH-P certified subclass with exact parameters/cost,
a concrete witness row, and the complementary balanced obstruction
boundary, without claiming M2 closure. Audit result: **PASS**.
