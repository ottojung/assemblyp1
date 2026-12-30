# Audit: `bl-balanced-33-family2-506` (#506, session 51)

**Verdict: PASS.**

Audited target: `c71da4d66a22d2dbb843cac3cad6b3837a1ef039`
(`research/506-s51-bl-balanced-33-family2-20261229`, "Add second balanced (3,3)
D4/D6 family2 note (#506)"). Audit branch (based on the target):
`research/506-s51-bl-balanced-33-family2-audit-20261229`. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2,
exactly `epsilon = 1/20`, `B = L`, primitive circular singleton own-length
`L`-spectrum fibre, unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither `h`
nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`). No closure claim.

## Checklist

- [x] **Target commit verified.** `git fetch origin
  research/506-s51-bl-balanced-33-family2-20261229` yielded
  `c71da4d66a22d2dbb843cac3cad6b3837a1ef039`; audit branch created from
  `FETCH_HEAD`.
- [x] **Verifiers reproduced (deterministic).**
  `python3 -I docs/research/verify_506_bl_balanced_33_family2.py` printed
  `TOTAL=3780 / W_FAMILY_MEMBERS=384 W_MAX_BETA=0.0474857231176188075... /
  V_FAMILY_MEMBERS=0 V_MAX_BETA=0 / W_STRUCTURES={(2, 2, 4): 384} /
  V_STRUCTURES={} / OK` (exit 0).
  `python3 -I docs/research/verify_506_bl_balanced_33_family2.py --mutate`
  printed `MUTATION FAIL (1 bad cases): G: MUT: forced failure` (exit 1).
  `python3 scripts/check-research-docs.py` passed.
- [x] **Scope lock respected.** Note is pinned to exactly `epsilon = 1/20`,
  `B = L`, balanced equal-composition primitive circular singleton
  own-length-`L` fibre truths, unknown length. No other noise rates, no
  general lower bound, no closure claim.
- [x] **No closure / no nonexistence claim.** §4-§5 state "obstruction /
  witness-search result inside these explicit families, not a proof that no
  balanced `(3,3)` non-`SEP*` pair exists at any `L>=72`"; §5 lists "No
  proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure" and "No
  balanced non-`SEP*` witness...".
- [x] **O1 / `L_cp` caveat present.** §0 imports the residual-map caveat
  (a non-`SEP*` pair alone is not O1 residual membership; O1 still requires
  `L > L_cp(C,k)` and residual-menu / singleton-fibre context,
  [bl-balanced-residual-506.md](bl-balanced-residual-506.md)). §5 also
  excludes O1 closure.
- [x] **W_m construction/properties.** For `W_m = (AG)^m (CT)^m` (`L=4m`,
  `m>=2`) manual spot-check (`m=2,3,5`) confirms balanced/length, `D(W_m,2)=4`
  at `T={2m-2,2m-1,4m-2,4m-1}` with local `(a[i],b[i])` pattern
  `(A,C),(G,T),(C,A),(T,G)`, independent of `m`; `D(W_m,1)=L` and `(2,2)`
  residue-cycle decomposition are checked by the verifier over
  `m=2..6,18,20,25,30,40,50,60`. Different from `B_m`. (Matches note §1.)
- [x] **V_m construction/properties.** For
  `V_m = A^m C^{m-1} T G^m T^{m-1} C` manual spot-check (`m=2,3,5`) confirms
  `D(V_m,1)=6` at `T={m-1,2m-2,2m-1,3m-1,4m-2,4m-1}` with pattern
  `(A,C),(C,T),(T,G),(G,T),(T,C),(C,A)`, independent of `m`; balanced/primitive
  checked by verifier over the same range. Different from `B_m`. (Matches §3.)
- [x] **D/shift (3,3) decomposition algebra.** For fixed `(a,delta)`,
  `e1=tsize+outside`, `e2=D-k_eq_b+outside`, hence
  `target=D+e1-e2=tsize+k_eq_b` with `outside=e1-tsize`; and
  `k = |M1∩M2| = (tsize-k_eq_b)+outside`, `s = tsize-k_eq_b`, `D=ham(a,b)`.
  This yields exactly feasible `(k,s,D) in {(1,0,4),(2,2,4)}` for `D=4,(3,3)`
  and only `(0,0,6)` for `D=6,(3,3)`, as stated. The verifier's `enum_33`
  enumerates all `tsize/k_eq_b/outside` combinations and enforces
  `ham(a,S)==e1`, `ham(b,S)==e2`, balanced, profile prefix `(3,3)`.
- [x] **W_m m-independent argument (D2).** `(1,0,4)` branch
  (`tsize=2,k_eq_b=2,outside=1`) is balance-blocked: the two-position
  `T`-compensation `-delta_comp(Teq)` is `(0,0,0,0)` or a two-plus/two-minus
  vector, never a single-letter difference `e_x-e_{a[i0]}` (all 6 pairs
  checked, finite/m-independent). Every letter occurs outside `T` for `m>=2`
  (each letter appears `m` times in `W_m` and `T` contains one of each), so
  no outside compensation exists. `(2,2,4)` local balanced count is exactly 8
  (48 local assignments, finite/m-independent). Together with exhaustive
  checked-range enumeration (384 members = 8 * 48 checked `m` values), this
  supports "exactly 8 ... for all `m>=2`" for this fixed `(W_m,2)` family.
- [x] **V_m m-independent obstruction.** D=6 forces `(0,0,6)` (20 candidates,
  `outside=0`, `Teq` of size 3). The composition shift depends only on the
  m-independent 6-position `T` pattern; all 20 are unbalanced (finite check).
  Exhaustive checked range confirms 0 balanced realizations. Representative
  unbalanced candidates still satisfy profile prefix `(3,3)`, profile sum
  `3L^2/4`, and structure `(0,0,6)` (sanity checked).
- [x] **Beta / structure reporting.** Max beta `0.04748572311761881` at `L=8`;
  checked `L>=72` max `0.04660299995986618` (`L=72`); all `W` realizations
  structure `(2,2,4)`, all SEP* (`< 0.40`). No V balanced realizations.
- [x] **Epistemic hygiene.** Claims are labeled as finite exhaustive
  enumeration + m-independent finite local/composition arguments + exact
  arithmetic (Decimal). No Lean claim. No general lower bound. No other noise
  rates.

## Repairs

None (R- none).

## Residual risk / notes (non-blocking)

- The verifier checks primitivity/balance/non-rotation/profile/structure/beta
  for realizations but does not explicitly certify singleton-fibre membership
  of `W_m`/`V_m`/`S`; this is inherited from the family-1 note's D/shift
  realization framing and is consistent with the stated ambient `P_L`
  convention. The note does not claim an O1 residual witness.
- The m-independent W/V arguments are finite local T-pattern proofs (correct
  for the stated family/base/shift); the exhaustive enumeration is over the
  checked `m` range `2..6,18..60` as reported.

## Ledger

- **Question:** Is the session-51 balanced `(3,3)` D4/D6 family2 note
  (`W_m=(AG)^m(CT)^m`, `delta=2`, D=4 (2,2)-cycle; `V_m` D=6 block-variant)
  mathematically/structurally sound as a scoped obstruction/witness-search
  note, with verifiers reproducible and no scope/closure overclaim?
- **Result:** PASS. Verifier and `--mutate` reproduced; `check-research-docs.py`
  passed; construction formulas, D/shift decomposition, W `(1,0,4)`
  compensation obstruction, W `(2,2,4)` local count=8, V `(0,0,6)` 20-candidate
  balance obstruction, beta/structure counts, and scope/epistemic caveats all
  check out.
- **Epistemic class:** independent audit (reproduced finite verifier + manual
  spot-check of constructions/decomposition) of a finite/computational
  family-enumeration note with m-independent finite local arguments.
- **Assumptions:** scope lock in `joint-input-linear-goal-506.md`
  (`epsilon=1/20`, `B=L`, balanced equal-composition primitive singleton
  own-length-`L` fibre, unknown length); imported 23struct/full-profile-polar /
  residual-map facts as cited by the note.
- **Evidence:** `python3 -I docs/research/verify_506_bl_balanced_33_family2.py`
  -> `TOTAL=3780 ... W_FAMILY_MEMBERS=384 W_MAX_BETA=0.0474857231176188075...
  V_FAMILY_MEMBERS=0 ... OK`; `--mutate` -> `MUTATION FAIL (1 bad cases): G: MUT:
  forced failure` (exit 1); `python3 scripts/check-research-docs.py` -> passed;
  manual spot-checks of W/V mismatch positions/patterns for `m=2,3,5`.
- **Failed approaches:** none (audit only).
- **Recommended next packet:** keep as a negative/witness-search family2
  obstruction note; only a genuinely new balanced-family/base/shift search or a
  proof-facing C-e2/BAL-BL-SEP argument should be promoted, and any O1 use must
  carry the `L>L_cp(C,k)` / residual-menu caveat.
- **Branch / commit:** `research/506-s51-bl-balanced-33-family2-audit-20261229`
  / (this audit commit, based on `c71da4d66a22d2dbb843cac3cad6b3837a1ef039`).
