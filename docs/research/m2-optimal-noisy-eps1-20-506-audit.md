# Independent audit: milestone-2 optimal-noisy epsilon=1/20 packet (#506 M2)

Status: **independent audit; Verdict: PASS with one minor finding (R-M2OPT-1, not repaired in this audit); no closure claim; no Lean.** 2026-12-31, branch `audit/506-s51-m2-optnoisy-eps1-20-20261231`, based on `origin/optimal-noisy` at `6950bc2d8` (the actual remote tip at audit time; the task prompt named `750a6a8674` as the current tip, but that object is not present in this worktree/origin state and `origin/optimal-noisy` resolves to `6950bc2d8`).

Audited object (brought in by cherry-pick for audit): branch `packet-506-milestone2-opt-noisy`, tip `b56608216` (ledger commit), primary packet commit `9239cc42f` ("Add milestone 2 note and verifier for optimal-noisy epsilon=1/20 (#506)"). Files audited:
- [m2-optimal-noisy-eps1-20-506.md](m2-optimal-noisy-eps1-20-506.md)
- [verify_506_m2_optimal_noisy_eps1_20.py](verify_506_m2_optimal_noisy_eps1_20.py)
- `PACKET-506-milestone2-opt-noisy-ledger.md` (ledger)

Scope lock (from [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), #506 milestone 2): exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output (`O(nL+L)` including empty inputs). No other noise rates; no closure claim; no general lower bound.

## 0. Verdict

| # | Check | Verdict |
|---|---|---|
| 1 | Packet verifier runs and passes as claimed | **PASS** (`python3 -I docs/research/verify_506_m2_optimal_noisy_eps1_20.py` -> `OK: 35 checks passed`) |
| 2 | Packet verifier `--mutate` fails as claimed | **PASS** (exits 1 with 6 failures: F_min row/k mutated, C_LO value mutated, SPREAD2 k/x1 mutated, U(a) member list mutated) |
| 3 | `python3 -I scripts/check-research-docs.py` passes | **PASS** (`research documentation integrity checks passed`) |
| 4 | Scope lock compliance (exactly 1/20, no other rates, neither h nor B, B>=L, 0<delta<=1/8, O(nL), n>=1) | **PASS** |
| 5 | No closure claim / no overclaim / no general lower bound / no Lean proof claimed | **PASS** (explicit "No closure of milestone 2", "unconditional milestone is not claimed", "No Lean proof", "no general lower bound or impossibility result is claimed") |
| 6 | Local file references resolve | **PASS** (packet verifier link check; audit verifier link check) |
| 7 | Core claims match cited sources | **PASS with minor finding R-M2OPT-1** (see §2) |

Overall: **Verdict: PASS** (minor finding recorded; no repair applied to the packet note in this audit).

## 1. What was run

- `python3 -I docs/research/verify_506_m2_optimal_noisy_eps1_20.py` -> `OK: 35 checks passed`.
- `python3 -I docs/research/verify_506_m2_optimal_noisy_eps1_20.py --mutate` -> exit 1, `35 checks, 6 failures` (confirms mutation sensitivity).
- `python3 -I scripts/check-research-docs.py` -> `research documentation integrity checks passed`.
- `python3 -I docs/research/verify_506_m2_optimal_noisy_eps1_20_audit.py` -> passes (this audit's independent checks).

## 2. Source-consistency checks

Checked against [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md), [length-ordered-tournament-506.md](length-ordered-tournament-506.md), [m2-plugin-506.md](m2-plugin-506.md), and [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):

- **Theorem M2-C**: the packet's statement matches the source theorem's key conditions and conclusion (L>=2, B>=L, 0<delta<=1/8, S in C_506(L), |S|<=B, n>=C N*(B,L,delta), S notin U(a)∪U(b)(n,delta); output is a rotation with probability >= 1-delta; worst-case O(nL) for n>=1 and O(nL+L) at n=0; receives only n,L,delta,reads; n-free superset by dropping conditions on n). The packet correctly labels it conditional and composed from cited audited statements.
- **F_min**: row list `1–15, 19–25, 27, 29–40, 42, 44–46`, `k = 39`, "35 distinct algorithms, counting the `R3` branch once" matches the source.
- **Constants**: `C >= 18 x 2^4140 + 1` matches source. `C_LO(39) = 6.825 x 10^14` matches source table row (`k=39 (reduced)`, budget `0.8279 delta`, `C_LO(k)=6.825 x 10^14`) and is arithmetically consistent with the source formula `C_LO(k) = 1.75 x 10^13 k` for 18 <= k <= 128 (`1.75e13*39 = 6.825e14`).
- **SPREAD2**: `L=262147` is prime; `k=55` equals `klog(L)` (smallest j with 5^(j+1) <= 4^(j+1)*L); `tau_0=2901=2*k+1`; `x1=131000` is in range; word `S = C A^{x1-1} C A^{L-x1-1}` has length L and is non-constant (hence primitive since L is prime). Matches source.
- **U(a)/U(b)**: source states `U(a)` is nonempty with `SPREAD2` (proved) and `SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P` (membership in `C_506` numerical); `U(b)` lies beyond `2^4137.8` letters and is not excluded. Packet matches.
- **Length-blindness citations**: Lemma 2(c) of [length-ordered-tournament-506.md](length-ordered-tournament-506.md) (two-point bound in the class of the true length) and Lemma 1(b) of [m2-plugin-506.md](m2-plugin-506.md) (`N*(B,L,delta) <= N*(B',L,delta)` for `B <= B'`) both exist and support the packet's claim.

### R-M2OPT-1 (minor, not repaired here)

The packet's constant caveat states "equality unless one of the judgement-level constants of rows 17-24 and 29 exceeds `2^4140`, or `K_M > 2^4123`". The source constant line for `F_min` states "equality unless a judgement-level constant of rows 19–24 and 29 is larger, or `K_M > 2^4123`" ([list-completeness-map-v2-506.md](list-completeness-map-v2-506.md), §2.1). Rows 17-18 are labelled judgement globally in the source but are **not** members of `F_min` (F_min is rows 1–15, 19–25, 27, 29–40, 42, 44–46). The packet's row range therefore includes two non-`F_min` rows. This does not affect the theorem, the bound direction, or scope compliance; it is a small source-fidelity inaccuracy in the caveat text. Not repaired in this audit (audit does not edit the packet).

## 3. Scope / overclaim check

- Exactly `epsilon = 1/20` only: stated. No other noise rates considered.
- No closure claim: explicit.
- No general lower bound / impossibility claim: explicit.
- No Lean proof claim: explicit.
- The conditional status is stated in the title context, plain-words summary, Theorem M2-C line, "What this does not show", and ledger. No unconditional closure is implied.
- The packet does not change the goal or the scope lock.

## 4. Evidence limits

- The packet verifier is a consistency/string/arithmetic verifier (it confirms cited strings/parameters and SPREAD2 arithmetic; it does not independently re-derive Theorem M2-C or the C_LO/budget table). This is acceptable for a summary note but means the audit relies on the cited source notes for the mathematical content.
- The packet verifier's `--mutate` mutates the source map, not the packet note.
- The numerical/judgement open-set memberships are reported as in the source; this audit does not re-run the underlying numerical witnesses.

## 5. Ledger

**Question.** Is the milestone-2 optimal-noisy `epsilon=1/20` packet (`packet-506-milestone2-opt-noisy`, tip `b56608216`) a scope-compliant, non-overclaiming, source-consistent summary of the cited merged family analysis?

**Result.** Verdict: PASS with one minor finding (R-M2OPT-1). The packet verifier passes (35 checks) and fails under `--mutate` as claimed; `scripts/check-research-docs.py` passes. The packet is scope-locked to exactly `epsilon=1/20`, makes no closure/lower-bound/Lean claim, and its Theorem M2-C/F_min/constant/SPREAD2/U(a)/U(b)/length-blindness claims match the cited source notes. R-M2OPT-1: the constant caveat names rows 17-24 and 29, but the source F_min constant caveat names rows 19-24 and 29 (17-18 are not in F_min); minor, non-load-bearing.

**Epistemic class.** Audit (source-consistency and scope check). No new mathematical claim; no closure claim.

**Assumptions.** Audit based on `origin/optimal-noisy` at `6950bc2d8` plus the cherry-picked packet commits from `packet-506-milestone2-opt-noisy` (`9239cc42f`, `b56608216`). The cited source notes are treated as the objects under audit context, not re-proved here.

**Evidence.** Commands above; [verify_506_m2_optimal_noisy_eps1_20.py](verify_506_m2_optimal_noisy_eps1_20.py); [verify_506_m2_optimal_noisy_eps1_20_audit.py](verify_506_m2_optimal_noisy_eps1_20_audit.py); cited source notes.

**Failed approaches.** None (audit only).

**Recommended next packet.** If desired, repair R-M2OPT-1 in the packet note (change rows 17-24 to 19-24 in the constant caveat, matching the F_min source line) on the packet branch; otherwise proceed with the substantive M2 work (remaining Theorem M2-C inputs / open-set questions).

**Branch and commit.** `audit/506-s51-m2-optnoisy-eps1-20-20261231`, based on `origin/optimal-noisy` (`6950bc2d8`).
