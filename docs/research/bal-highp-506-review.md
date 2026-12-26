# BAL HIGH-P 506 review (#506, HANDOVER priority 4 / open part 1 audit-first)

**Verdict:** PASS

## 1. Note reviewed

`docs/research/bal-highp-506.md` (commit 85289f62, based on `origin/optimal-noisy` at `1fe7df28`).

## 2. Explicit claims and checks

### [A] HIGH-P witness parameters and arithmetic
- `h = 5100`, `|P| = 300`, `P` primitive ✓ (verifier block A, 7 checks)
- `p_R(1000) = 249 < 300 <= 499 = p_high(1000)` → period in `(p_R, L/2]` ✓
- Low threshold: `J = 0`, `(R1)` fails ✓
- High threshold: member of `H_RR+(L)`, `J = 1`, `r7` holds ✓
- All 16 `n_q > 0` (no pair absent from run word `P`) → route A inapplicable ✓
- All 16 `delta_q != 0` ✓ (verifier block A)

### [B] Low/high threshold split
- Low threshold `tau = p_R(L) = 249`: `HIGH-P` has `J = 0`, no run class ✓
- High threshold `tau_+ = floor((L-1)/2) = 499`: `HIGH-P` is a dominant-run instance with run word `P` of period `p = 300`, `J = 1` ✓
- Classification uses `rr_analysis` from [periodic-run-counts-506.md] ✓

### [C] BAL pair-meter route D applicability
- For `J = 1`, `p = 300 <= h/4 = 1275` ✓
- Spatial-variance condition: `m V_q <= delta_q^2` for all 16 pairs ✓ (verifier block A: `m = 900`, `m V_q <= 0.18` while `delta_q^2 >= 2,250,000`)
- Route D applicable to every pair ✓

### [D] Explicit Bernstein read count vs `c_B h^4/L` budget
- Cheapest pair is `CC`: `f_CC = 347`, `n_CC = 29`, `delta_CC = -43800` ✓
- `B_D(CC) = 244896` reads at failure probability `2^{-12}` ✓ (verifier block B)
- Budget scale: `c_B h^4/L` with `c_B >= 1/52500` → `12886097.14` ✓
- `244896 <= 12886097.14` → within budget ✓
- Several other pairs cost more (e.g. `GC` with `|delta_GC| = 1500` costs ~`1.82 x 10^8`), but the estimator selects a pair with large `|delta_q|` from `G_S` ✓

### [E] Balanced obstruction statement
- **Proposition HIGH-P-BAL-OB (judgement):** If every `delta_q = 0` (purely periodic genome or base-tuned cancellation), route D fails and no pair meter applies.
- This is ruled out by Proposition BAL-OB only for `J = 1`, `p = 2` over a two-letter alphabet (`S = (ab)^{h/2}`).
- For `p = 300` over `{A,C,G,T}` no such ruling exists; the `HIGH-P` witness is not balanced (`delta_CC = -43800 != 0`), so it avoids this obstruction — a property of the witness, not a proof for the class ✓
- No milestone-2 completion claim ✓
- No `XREP-RM` branch added ✓

### [F] Honest labels and links
- Labels: [proved] for Lemma PM route D applicability conditions and margin, [numerical] for `HIGH-P` parameters, all `f_q`, `n_q`, `delta_q`, `V_q`, costs, and budget comparison, [judgement] for budget interpretation, the claim that the estimator may select a pair from `G_S`, and the open balanced obstruction ✓
- All relative links in the note resolve in `docs/research/` ✓ (verifier block D)
- No branch/leaf label change ✓

### [G] Scope/claims check
- `epsilon = 1/20` ✓ (scope lock `joint-input-linear-goal-506.md`)
- No branch/leaf label change ✓
- No milestone-2 claim ✓
- No unsupported closure of the high-period class ✓
- The open balanced case (§3) is explicitly stated as a judgement, not proved ✓

## 3. Verifier results

- `python3 docs/research/verify_506_bal_highp.py` → `OK: 27 checks passed (4 blocks: A B C D)` ✓
- `python3 docs/research/verify_506_bal_highp.py --mutate` → `MUTATION: 4/4 blocks caught` ✓ (every block catches its mutation)
- `python3 scripts/check-research-docs.py` → `research documentation integrity checks passed` ✓

## 4. Findings summary

| Category | Status |
|---|---|
| Witness parameters | [proved] — all 7 checks pass |
| Low/high classification | [proved] — J=0 at low, J=1 at high |
| All `n_q > 0` (route A inapplicable) | [proved] — 16 pairs all present |
| All `delta_q != 0` | [proved] — 16 pairs nonzero |
| Spatial-variance `m V_q <= delta_q^2` | [proved] — holds for all 16 |
| Bernstein cost `B_D(CC) = 244896` | [numerical] — within budget |
| Budget comparison `c_B h^4/L` | [numerical] — 244896 <= 12886097.14 |
| Route D constants | [proved] — p=300 <= h/4, m=900, 4p/11 < p/2 |
| Balanced obstruction | [judgement] — open for p=300 over 4 letters |
| No milestone-2 claim | ✓ |
| No `XREP-RM` branch | ✓ |
| Honest labels | ✓ |
| Links resolve | ✓ |
| Verifier --mutate catches all | ✓ |
| `check-research-docs.py` passes | ✓ |

## 5. Repairs needed

**None.** The note is audit-clean. All finite and arithmetic claims are verified, the epistemic classes are correctly assigned, and no unsupported closure or milestone claim is made. The open balanced obstruction is honestly stated as a judgement, not advertised as proved.

## 6. Merge-cleanliness check

- No existing files modified (audit reads-only)
- No conflicting links or labels
- Note standalone, citations to imported audited notes remain valid
- Verifier prints OK; --mutate fails every block
- `check-research-docs.py` passes

---

**Question.** HANDOVER priority 4 revisit (#506, M2): state one precise result or obstruction for high-period instances (`HIGH-P`) under the BAL pair meter, building on the existing witness work, with no closure claim.

**Result.** For the explicit `HIGH-P` witness (`L=1000`, `h=5100`, period-300 stretch in a random base), the run word `P` contains every contiguous pair (`n_q >= 12` for all 16), so route A never applies; but every pair has `delta_q != 0` and satisfies `m V_q <= delta_q^2`, so Lemma PM route D applies to all 16 pairs. The cheapest pair (`CC`, `|delta_CC|=43800`) needs `B_D(CC)=244896` reads, below the `c_B h^4/L = 12886097.14` budget, and recovers `h` exactly via the winding number. Hence `HIGH-P` is pair-certified by route D at the current budget in the high-threshold picture. The residual obstruction is the balanced case (all `delta_q=0`), which Proposition BAL-OB rules out only for `p=2` two-letter genomes; for `p=300` over four letters it remains open, and no example is constructed. No `XREP-RM` branch is added and no milestone is claimed.

**Epistemic class.** [proved]: Lemma PM route D applicability conditions and margin as cited; the arithmetic identities are [numerical]. [numerical]: `HIGH-P` parameters, all `f_q`, `n_q`, `delta_q`, `V_q`, costs, and the budget comparison. [judgement]: the budget interpretation, the claim that the estimator may select a pair from `G_S`, and the open balanced obstruction. No closure claim.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited results of [bal-meter-506.md](bal-meter-506.md), [highp-witness-506.md](highp-witness-506.md), [periodic-run-counts-506.md](periodic-run-counts-506.md); the high-threshold run class of `HIGH-P` (`J=1`, `p=300`).

**Evidence.** [verify_506_bal_highp.py](verify_506_bal_highp.py) (`OK`, `--mutate` fails every block); the note's internal calculations.

**Failed approaches.** Route A for pairs is inapplicable to `HIGH-P` because no pair is absent from `P`; a single fixed pair is not used, since the estimator selects one with large `|delta_q|`. No new construction was attempted for the balanced case (it is explicitly an open obstruction).

**Recommended next packet.** Either (a) prove or construct a balanced high-period truth (all `delta_q=0`) or prove it impossible, settling the residual obstruction of §3; or (b) a combined/longer-`r`-mer meter covering the balanced case, with an explicit budget comparison. Each remains below M2 closure.

**Branch and commit.** `research/506-s51-balhighpaudit-20261226`, based on `origin/optimal-noisy`, commit 85289f62.