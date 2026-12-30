# Audit: balanced `(2,4)` direct `D`-constraint realization at `L>=196` (`epsilon=1/20`)

**Audit target:** `5620006cca1ac825515b2913ad66ce18350df423`
(`research/506-s51-bl-balanced-24-l200-construct-20261229`)
**Audited artifact:** `docs/research/bl-balanced-24-l200-construct-506.md`
and `docs/research/verify_506_bl_balanced_24_l200_construct.py`
**Base:** `origin/optimal-noisy` (audit branch
`research/506-s51-bl-balanced-24-l200-construct-audit-20261229`)
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only; exactly `epsilon=1/20`; `B=L`; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for
`n>=1` including preprocessing and output).

## Commands run

- `python3 -I docs/research/verify_506_bl_balanced_24_l200_construct.py`
  -> `OK (146 checks)` (A=53, B=61, C=64, D=136, E=146 cumulative).
- `python3 -I docs/research/verify_506_bl_balanced_24_l200_construct.py --mutate`
  -> `MUTATION FAIL (Phi threshold at L=196 detected)`, exit 1.
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## Checklist

| Item | Result | Notes |
|---|---|---|
| Target commit / branch verified | PASS | `FETCH_HEAD` = `5620006cca1ac825515b2913ad66ce18350df423`; note+verifier only. |
| Verifier runs / deterministic / stdlib-only | PASS | Stdlib only (`argparse, random, collections.Counter, decimal`). Deterministic (`random.seed(506024040)` for the random-search block). `--mutate` exits 1. |
| Phi threshold arithmetic (`(2,4)`) | PASS | Independent Decimal recomputation: `U_{2,4}(192)=f^2+f^4+Phi(192,2,4)=0.3978773555... <=0.40`; `U_{2,4}(196)=0.4044743455... >0.40`; `U_{2,4}(200)=0.4110713351...`. Verifier checks all `4|L, 8<=L<=192` certified and `196,200` uncertified. First uncertified is `L=196`. |
| Phi-maximal profile identity | PASS | For `L=196,e1=2,e2=4`: `n=194, M=28806, total_excess=9218, cap=192, k=48, rem=2`, giving profile `[2]+[4]*49+[194]+[196]*145` (sum `28812=3L^2/4`, length 196) and beta `=f^2+49*f^4+f^194+145*f^196 = U_{2,4}(196)`. |
| Explicit `D`-constraint realization | PASS | `m=49,L=196`: `g_m="TGTACGCA"+("TGCA")^(m-2)`, `S_m="CGTACGTA"+("TGCA")^(m-2)` (swap at 0,6). Independent check: both balanced/primitive, not rotations, `mm(g,S)=2`, `mm(rot_4 g,S)=4` (and `mm(rot_192 g,S)=4`), `D_g(4)=mm(g,rot_4 g)=4`, profile `{2:1,4:2,6:46,190:47,194:2,196:98}`, `sum=28812`, `beta=0.1190635411...<0.40`. |
| Family checks (`m=5,10,20,30,40,49,60`) | PASS | Verifier checks balance/primitivity/swap/D_g(4)/`(e1,e2)=(2,4)`/full shape invariants/sum/beta<0.40 for all listed `m`; exact Counter shapes asserted for `m=5,10,49`. Shape invariants fully determine the listed-m profile (`1+2+(m-3)+(m-2)+2+2m=4m`). |
| Bounded search claims | PASS (with R-001 wording) | Exhaustive over D-admissible swaps (`D in {4,5,6}`, any delta) for `L=40,80`: 24-pairs found, best beta `0.11906...<0.40`. For `L=196,delta=4,D=4`: verifier enumerates all 188 admissible swaps and checks all 94 yielding `(2,4)`; all beta `0.11906...` same shape. Random near-periodic search (`L=40`, 20 perturbations + C(12,2) structured swaps, `delta<=20`, `D in {4,5,6}`, seed fixed): finds 24-pairs but no non-SEP*. |
| D-constraint / floor sanity | PASS | `D_g(4)=4`; sampled `D_g(delta)>=4` for `delta in {1,2,3,4,5,7,8,49,98}`; triangle `D_g(4)=4 <= e_0+e_4=6`. |
| No closure / no overclaim | PASS | Explicit: "No non-`SEP*` balanced `(2,4)` witness is exhibited"; "No proof that no balanced non-`SEP*` `(2,4)` pair exists"; "No proof of the profile shape for all `m>=5` (only checked for listed `m`)"; "No closure of BAL-BL-SEP, O1/O2/O3, or milestone 2"; "No general lower bound, no Lean-checked statement". |
| O1/L_cp caveat | PASS | O1/O2/O3 closure explicitly denied; recommendation keeps "O1/`L_cp` and non-closure explicit". (No L_cp claim is made.) |
| Scope lock (`epsilon=1/20`) | PASS | Note states scope lock and `epsilon=1/20`, `B=L`, primitive circular singleton own-length `L`-spectrum fibre, unknown length `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads, common length `L`, estimator gets neither `h` nor `B`. No other noise rates, no general lower bound, no milestone completion claim. |
| Imported-fact consistency | PASS | `D_w(h) notin {1,2,3}` matches [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md) Lemma 1 (proved). `(2,4)` Phi-uncertified-at-large-L is consistent with [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md) (which gave the rough example `L>=200`); this note sharpens to the exact first uncertified length `L=196` with verifier support. |

## Repairs

- **R-001 (minor wording, non-blocking):** Section 3 / Section 6 / ledger
  describe the `L=196` `D=4,delta=4` check as "deterministic sampled" /
  "sample". The verifier actually enumerates all 188 admissible
  `D=4,delta=4` swaps and checks every one (94 give `(2,4)`). Recommend
  "exhaustive over `D=4,delta=4` admissible swaps" (or equivalent) to avoid
  understating the check.
- **R-002 (minor wording, non-blocking):** Section 6 says "exact profile
  shape for `m=5,10,49`" while the code checks the full shape-determining
  invariants for all listed `m=5,10,20,30,40,49,60` (and asserts full
  Counters for `m=5,10,49`). Recommend stating that the full shape is
  verified for all listed `m` (with explicit Counters additionally shown for
  `m=5,10,49`).

## Verdict

**PASS with repairs (R-001, R-002; minor wording only).**

The construction, Phi-threshold arithmetic, profile/sum identities,
D-constraint sanity, bounded-search non-witness claim, and scope/closure
caveats are supported by the verifier and independent recomputation. No
closure claim is made; O1/O2/O3/milestone-2 remain open; scope remains
exactly `epsilon=1/20`.

## Ledger

- **Question:** Independent audit of `5620006cca1ac825515b2913ad66ce18350df423` (balanced `(2,4)` direct `D`-constraint realization note/verifier, `#506`).
- **Result:** PASS with repairs R-001/R-002 (minor wording). Core claims verified: first `(2,4)` Phi-uncertified length is `L=196` (`U_{2,4}(192)<=0.40<U_{2,4}(196)`); explicit balanced primitive non-rotation swap realization at `L=196` gives `(e1,e2)=(2,4)`, `D_g(4)=4`, profile `{2:1,4:2,6:46,190:47,194:2,196:98}`, `beta=0.11906<0.40`; listed-family shape/sum/beta checks pass; bounded D-admissible swap searches find no non-`SEP*` `(2,4)`. No closure/O1-L_cp/scope issues.
- **Epistemic class:** audit (independent recomputation + verifier replay + mutation check + source consistency check).
- **Assumptions:** scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; balanced equal-composition `B=L` primitive pairs (`4|L`, `n_a=L/4`); imported `Phi`/orbit/floor facts as cited.
- **Evidence:** `python3 -I docs/research/verify_506_bl_balanced_24_l200_construct.py` -> `OK (146 checks)`; `--mutate` -> `MUTATION FAIL ...`, exit 1; `python3 scripts/check-research-docs.py` -> pass; independent Decimal/profile/D-constraint recomputation (recorded above).
- **Failed approaches:** None (audit). Note's own obstruction recorded: direct `D=4` swap gives only 3 alignments at `<=4` (beta 0.119), far from the Phi-maximal 50-alignments-at-`<=4` requirement at `L=196`.
- **Recommended next packet:** Apply R-001/R-002 wording fixes if touching the note; otherwise keep as non-blocking audit record. Substantive next packet per note: prove the family profile shape for all `m>=5` / structural upper bound for near-periodic `D=4` swaps, or search for a non-`SEP*` `(2,4)` witness under other `D`-realizations (`D=5/6` or non-swap `S`) while keeping O1/`L_cp` and non-closure explicit.
- **Branch / commit:** `research/506-s51-bl-balanced-24-l200-construct-audit-20261229` / (this commit)
