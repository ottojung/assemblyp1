# Independent audit: const-rows-19-24-506 proof-hygiene note (#506, rows 19-24 explicit constants)

**Date:** 2026-12-25  
**Audit target:** `origin/research/506-s51-const1924-20261225` at `4df0b2ba846516dd00562d4c302817aae50a88d0` ("Record explicit constants for map rows 19-24 (#506)"). Audited from scratch (this audit did not author the target).  
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; unknown-length primitive circular singleton-fibre truths of unknown length `h >= L >= 2`; uniform-start iid oriented reads of common length `L`; estimator gets neither `h` nor `B`; `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output). No milestone 2 claim; no general lower bound.  
**Sources checked:** `docs/research/const-rows-19-24-506.md` and `docs/research/verify_506_const_rows_19_24.py` at target; `docs/research/bounded-ambiguity-length-certificate-506.md` (§1-§6), `docs/research/verify_506_bounded_ambiguity_length.py`, `docs/research/audit-reconciliation-538-20261211.md` (PR #538 / session-45); `docs/research/gap-elimination-markers-506.md` (§1-§6), `docs/research/verify_506_gap_markers.py` (session-46 review, PR #543); `docs/research/list-completeness-map-v2-506.md` (§1.1/§1.3, repair status / R-V2-5) at target.  
**Verifier rerun (this audit):** `python3 -I docs/research/verify_506_const_rows_19_24.py` -> `OK: const-rows-19-24-506 checks passed (5 blocks: A-E)` (exit 0). `python3 -I docs/research/verify_506_const_rows_19_24.py --mutate` -> `OK: --mutate caught 7/7 mutations` (exit 1 on uncaught mutation path; caught all). `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## 1. Constants/bounds vs cited source lines (arithmetic)

**Verdict: PASS with repair R-C1924-1 (prose-only arithmetic/location error in GEM selection bound).**

Rows 19-23 (`BALC_Q`, Q=2..6), source `bounded-ambiguity-length-certificate-506.md` / `verify_506_bounded_ambiguity_length.py`:

| Note claim | Source check | Arithmetic | Verdict |
|---|---|---:|---|
| `Q in {2,3,4,5,6}` (rows 19-23), `Q=1` row 18 | §1 fixes `1 <= Q <= 6`; map row split 18/19-23 | n/a | OK |
| `C_Q = 2^28 (Q+1)^2` | §3 line "Set ... C_Q = 2^28 (Q+1)^2" | `2^28=268,435,456`; Q=2..6 give 2,415,919,104 / 4,294,967,296 / 6,710,886,400 / 9,663,676,416 / 13,153,337,344 | OK |
| `m = C_Q * L^3`, `g = t+2` | §3 "Use m = C_Q L^3 fresh reads..."; §4 "Use g = t+2 independent groups" | direct | OK |
| certificate-half guard `(m+1)*g <= floor(n/2)`, i.e. `n >= 2*(C_Q*L^3 + 1)*(t+2)` | §5 "If (m+1)g <= floor(n/2)..." | algebraic rearrangement | OK |
| `e = 1/(256 L^2)`, `eta = exp(-2a^2/L) <= 2^(-32b)` | §3 "Set e = 1/(256 L^2), so eta <= e..." and Hoeffding gives `eta=exp(-2a^2/L) <= 2^(-32b)` (with `a=ceil(sqrt(16 L b))`) | `2*a^2/L >= 32b` => `eta <= e^{-32b ln 2}=2^{-32b}` | OK |
| anchor/threshold params (`epsilon=1/20, lambda=14/15, p0=29/300, a=ceil(sqrt(16 L b)), b=ceil(log2 L), T_j=p0 L + (8j+4)a, j=0..Q`) | §1/§2 lines 99-127 | direct | OK |
| near-full `A_Q` (PR #536) `Q=2..6: 51,53,56,56,57` (`Q=1:47`); full `26,34,46,61,80,103` | §5 "A_Q(near-full)=47,51,53,56,56,57 and A_Q(full)=26,34,46,61,80,103" | direct | OK |
| separation constant `12(Q+1)` gives `D_s(S) >= 2k + 12(Q+1)a_h` | §1 premise (A) | direct | OK |
| per-group failure `<= 1/32` (anchor `<=1/64` + frequency union `<=1/64`) | §2 anchor failure `<=4L 2^(-32b) <= 1/64`; §3 union `<=2^17(Q+1)^2/C_Q <= 1/64`; §4 "Group failure probability is <= 1/32..." | `1/64+1/64=1/32` | OK |
| majority failure `<= 2^g (1/16)^(g/2) = 2^-g <= delta/4` | §4 states this formula/value | identity `2^g*(1/16)^(g/2)=2^-g` is algebraically correct; also `2^-g = 2^(-t-2) <= 2^-t/4 = delta/4`. The source gives per-group failure `<=1/32` but writes the majority formula with `1/16` (a safe upper bound since `p<=1/32<=1/16`); the note faithfully reproduces the source. | OK (faithful; compressed justification inherited from source) |
| total error `<= delta/2` (or `<= delta/4` in small-sample full-length branch) | §5 "union bound gives error <= delta/2 (or <= delta/4 in small-sample full-length branch)" | direct | OK |
| work per group `O_Q(mL + L)`; overall `O_Q(nL + L)` worst-case, saturating products | §4 "work per group is O_Q(mL + L)"; §1/§5 overall | direct | OK |
| sufficient samples `O_Q(L(t+log L))` for `B=L`; `O_Q(L^3 t)` for `B>L` in near-full band | §1 lines 70-71; §5 detail | direct citation of source form | OK |

Row 24 (`GEM`), source `gap-elimination-markers-506.md` / `verify_506_gap_markers.py`:

| Note claim | Source check | Arithmetic | Verdict |
|---|---|---:|---|
| `n >= C * L^3 * t`, `t>=3`, absolute `C` | §1 "when n>=C L^3 t, for an absolute constant C" | direct | OK |
| `J = ceil(log2 K)`, `K = 4 + 16*s_max + 64*binom(s_max,2) = O(L^2)`, `s_max=floor(9L/10)` | §2-§3 | direct (K counts 1/2/3-offset patterns) | OK |
| `m_j = ceil(2R^2/u^2) (t+j+8) = 32768 * L^2 * (t+j+8)` (`R=8`, `u=1/(16L)`) | §3 | `2*64/(1/(256*L^2))=128*256*L^2=32768*L^2` | OK |
| selection samples `O(L^2 J (t+J)) = O(L^3 t)`; work `O(L^4 t)` | §3 | geometric/series argument; `J=O(log L)` | OK |
| selection failure `<= 6*2^(-t-7) < 2^(-t-4)` | §2 | `6/128=0.046875 < 0.0625` | OK |
| certification `R=8`, `V = 90*R^2 + 100 = 5860`; `m = 2^14 * V * L^3 = 96,010,240 * L^3`; `g = t+4` | §4 | `V=90*64+100=5860`; `16384*5860=96,010,240` | OK |
| certification failure `<= 2^g (1/64)^(g/2) = 2^(-2g) <= 2^(-t-4)` | §4 | `2^g*2^(-3g)=2^(-2g)`; `2^(-2t-8) <= 2^(-t-4)` for `t>=-4` | OK |
| reconstruction `R4=16`, `m_rec = 512 * R4^2 * L^2 * (t+ceil(log2(8L))+8) = 131,072 * L^2 * (t+ceil(log2(8L))+8)` | §5 | `512*256=131,072` | OK |
| reconstruction failure `<= 2^(-t-7)` on good earlier events | §5 | direct | OK |
| total failure `<= 2^(-t-4) + 2^(-t-4) + 2^(-t-7) < 2^-t` | §6 | `1/16+1/16+1/128=17/128 < 1/8` for `t=3` (and scales by `2^-t`) | OK |
| work `O(nL+L)` bounded-word worst-case (guarded) | §1/§6 | direct | OK |

Conservative GEM constant (derived in the note, not named by source): selection/cert/rec bounds give `C_GEM=228,436,652` as a sufficient absolute constant. The component sum is correct (`480,598 + 224,023,894 + 3,932,160 = 228,436,652`). The cert bound is tight at `t=3` (`7/3*96,010,240=224,023,893.33...`). The reconstruction worst checked point `L=2,t=3` is correct (ratio `327,680`). The selection bound is safe but its prose gave a wrong worst-case location/formula.

**R-C1924-1 (repaired in this audit):** the selection line claimed "worst checked `L=2`, `J=8`" and wrote the decay formula as `32768*J*(1+J/3)/L`. In fact `L=2` gives `J=5` and ratio `~354,987`; `L=4` gives `J=8` but ratio `~316,757`; the checked maximum over `L=2..199999` (`t=3`) is `<356,808` at `L=3, J=7`. The correct ratio formula is `16384*J*(J+21)/(3*L)` (same `log^2(L)/L` decay). The numeric bound `480,598` and the `C_GEM` sum remain safe; only the explanatory prose was wrong. Fixed by narrowing the prose and labelling `R-C1924-1` in `const-rows-19-24-506.md`.

## 2. Judgement/absolute status vs map v2 / R-V2-5

**Verdict: PASS.**

- Map v2 table (§1.1) labels rows 19-23 as `absolute` and row 24 as `absolute (n >= C L^3 t)`, with the global caveat "The read constants of rows 17–24 and 29 are [judgement], as in map §2.1 \"Conversions\"." (and §1.3 repeats "judgement: rows 17–24 and 29"). R-V2-5's relevant effect is exactly this inclusion of row 29 and the `K_M <= 2^4123` equality caveat (row 29 is outside this note's scope).
- The note is consistent and honest: for rows 19-23 it keeps the map's "absolute" label but explicitly records that the source does **not** name one absolute numeric `c_q` / `C_2(Q)` for the whole estimator in `N*` units, only explicit internal parameters (`C_Q,m,g,e,eta,...`) plus an imported unnamed `C_gen`; therefore "map's \"absolute\" label remains accurate [judgement]". For row 24 it records the source's "absolute constant C" form and a conservative computed numeric consequence, labelled "not claimed optimal or named by the source", and marks the map label accurate as a naming convention.
- The note does not promote rows 19-24 to a named end-to-end `N*` constant; it does not hide the unnamed `C_gen` dependency (BALC) or the unnamed source `C` (GEM). This matches the map's judgement caveat.
- Scope boundary is explicit: rows 17-18/29 not extracted; row 29 handled by the companion row-29 note (and its "absolute"/judgement treatment is R-V2-5-consistent per map v2).

## 3. Verifier rerun and coverage

**Verdict: PASS (with coverage caveat; no blocker).**

Rerun (this audit, after R-C1924-1 prose fix): `python3 -I docs/research/verify_506_const_rows_19_24.py` passes (exit 0); `--mutate` catches 7/7 mutations (A,B,B2,C,D,E,E2), exit 1. The verifier is stdlib-only and makes no external network calls.

Coverage (what it actually tests): C_Q formula values/monotonicity and cert-half arithmetic (A); group-failure sum and majority/`2^-g <= delta/4` identities over finite ranges (B); GEM component constants and failure identities (C); GEM conservative bound inequalities over declared finite ranges (`L<=199999` for selection/rec ratio checks, `t<=999` cert, exact total grid `L<=199,t<=49`) plus component sum (D); BALC `A_Q` tables, fallback numeric implication `L<=4999`, threshold-separation inequality (E).

Coverage limits (not bugs): it does not read source notes or prove the analytic source statements; it does not model the `p<=1/32<=1/16` justification step explicitly (it checks the algebraic identity the source states); it does not check asymptotic O(...) claims; the mutation set is small but hits every block. These limits are acceptable for a proof-hygiene constant-extraction note because the note's claims are arithmetic/bound extractions and the analytic claims remain cited as [proved, source].

## 4. Scope / labels / non-claims

**Verdict: PASS.**

The note states "Status: research note (proof-hygiene / constant extraction), not Lean-checked"; "No new theorem is proved; no milestone 2 completion is claimed"; scope lock points to `joint-input-linear-goal-506.md`. It labels rows as [proved]/[proved, source]/[proved arithmetic from source formulas... finite range check]/[judgement] appropriately. Non-claims are explicit: no uniform 5% theorem, no milestone 2 completion, no Lean claim; BALC limited to subclass (A), `Q<=6`, near-full band; GEM limited to marker hypothesis in `L < h < 4L/3` and not competitive at `B=L`. No `sorry`/`axiom`/`admit` introduced. No GitHub posting/merge performed.

Overall for merge into `optimal-noisy`: **PASS with repairs applied (R-C1924-1: corrected wrong GEM selection worst-case location/formula prose; numeric bound unchanged/safe).** The constants/bounds checked match the cited source lines and arithmetic; judgement/absolute status is honest and consistent with map v2 / R-V2-5; verifier passes and mutations are caught; scope/labels are honest and no milestone 2 claim is made.
