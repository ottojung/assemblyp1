# Independent audit: `B = L` log-close rivals near-period orbit note (#506, `epsilon = 1/20`)

Status: **audit note (PASS with repairs); not Lean-checked; no milestone 2 closure claim.** Audit branch `research/506-s51-m2contestblresidualaudit-20261228`, based on `origin/optimal-noisy` at `8af1f3b8`. Target audited: `origin/research/506-s51-m2contestblresidual-20261227` at `7dfda012` (`docs/research/bl-logclose-orbit-506.md`, `docs/research/verify_506_bl_logclose_orbit.py`, and its ledger). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Proposition items 1-5

Verdict: **PASS with repairs (R-BLO-1)**.

- Item 1 (log-near-period): Triangle inequality `D_g(delta) = mm(rot_{rho2}g,rot_{rho1}g) <= e_{rho2}+e_{rho1} = e_(1)+e_(2)` is directionally correct; rotation invariance of Hamming distance is used correctly. The imported bound `e_(1)+e_(2) < d_log+d2_log <= tau_*` is not strengthened. Tie-breaking for `rho1,rho2` (smallest `(value,index)` lexicographically, sequential) matches the verifier and yields the two smallest profile values.
- `D_g(delta) >= 1` from primitivity is true but not sharp: along each cycle of `i -> i+delta (mod L)` (cycle length at least 2) a nonconstant cyclic word needs at least two transitions, and `D_g(delta)=0` would be a nontrivial period, contradicting primitivity. Hence `D_g(delta) >= 2`. **Repair R-BLO-1 (2026-12-28):** note/verifier strengthened to `>= 2` (mutation threshold `>= 3`).
- Items 2-5 (orbit closure, subadditivity, Lipschitz/value upper, symmetric copies): statements and inequalities are correct. Subadditivity `D_w(a+b) <= D_w(a)+D_w(b)` is justified by the standard triangle split. Lipschitz `|e_{r+delta}-e_r| <= D_g(delta)` and the derived `e_{rho1+k delta} <= e_(1)+k D_g(delta)` are correct. No hidden `L>=2` issue beyond the imported `d_log+d2_log <= tau_*` (verified on a grid and analytically for `L>=2`).
- Hidden assumptions checked: primitivity of `g,S` (subset of `P_L`) is required and stated; `delta != 0` follows from `rho1 != rho2`; `L>=2` is the setting. No additional hidden assumptions found.

## 2. Imported facts

Verdict: **PASS**.

- Lemma S (tournament-bl-logsep-506.md): used only as imported; the orbit note adds the primitivity sharpening `D>=2`, which is a consequence, not a strengthening of Lemma S's conclusion.
- `d_log(L)+d2_log(L) <= tau_*(L)` for `L>=2`: verified numerically on `L=2..10^6` (via the imported checkers) and analytically (`(L-1)/0.046 <= 1.0005 L`).
- Profile sum identity and polarization: not restated as new claims in the orbit note; only referenced. No strengthening detected.

## 3. Verifier

Verdict: **PASS with repairs (R-BLO-2)**.

Baseline: `python3 -I ...verify_506_bl_logclose_orbit.py` prints `OK: 3844820 checks`; `--mutate` prints `MUTATION FAIL` (exit 1).

Original gaps found and repaired:
- Symmetric `S` block did not check the value-upper bound `eS[curr] <= esS[0]+k DS_delta` nor the particular subadditivity consequence `k DS_delta < tau_* => DkS < tau_*`. **Repair R-BLO-2 (2026-12-28):** added both checks.
- Added an explicit `sorted(eS)==sorted(e)` regression check for the "same multiset" claim.
- `D`-positivity thresholds tightened from `>=1` to `>=2` (and mutations to `>=3`) per R-BLO-1.

Mutation testing (21 mutations run, all recorded):
- Failing (statement-level / operator flips): `M1` triangle tighten, `M2` positivity, `M3` orbit closure, `M4` subadditivity, `M5` Lipschitz, `M8` sum identity, `M9` beta tolerance, `M10` delta nonzero, `M11` S Lipschitz, `M12` S positivity, `M14` S tau, `M15` S orbit closure, `M17` multiset symmetry, and gross flips `M6b`, `M7b`, `M13b`, `M16b`.
- Passing (tighten-by-1): `M6` value upper, `M7` `D_delta < tau_*`, `M13` subadd tau, `M16` S value upper. These bounds carry slack of roughly 2-3 for the sampled pairs (and the gross flips above fail), so the checks are non-vacuous at the operator level but not tight on the sampled suite. No production change required beyond documentation.

Blocks [O1]-[O5] now exercise the stated claims numerically, including symmetric copies and imported identities.

## 4. Ledger and evidence

Verdict: **PASS**.

- Target ledger (`PACKET-506-s51-m2contestblresidual-20261227-ledger.md`) records branch `research/506-s51-m2contestblresidual-20261227`, content commit `06c51a15`, assumptions `epsilon=1/20`, `lambda=14/15`, `P_L`, `L>=2`, non-SEP* B=L pair, primitive `g,S`.
- Explicitly warns that Family I is not emptied, no milestone-2 closure, no general lower bound, no Lean claim. Matches the note's sections 5-6.
- No leaf/milestone label changes; no gap-map changes.

## 5. Docs integrity and merge cleanliness

Verdict: **PASS**.

- `python3 scripts/check-research-docs.py` passes.
- `verify_506_m2_gap_map.py` not touched.
- Branch is based on `origin/optimal-noisy` (`8af1f3b8`); target files were copied from the audited commit (cherry-pick of `7dfda012` brought only the ledger, since the note/verifier pre-existed on that branch). No merge of the stale target base, no unrelated files. Additions only on this branch plus the two repaired target files.

## Repairs applied

- **R-BLO-1 (2026-12-28):** `D_g(delta) >= 1` sharpened to `>= 2` (and symmetrically for `S`) in `bl-logclose-orbit-506.md` (items 1, 4, quantitative reading, ledger result) and in `verify_506_bl_logclose_orbit.py` (thresholds `>=2`, mutations `>=3`), with a cyclic-transition justification. No label/gap-map change.
- **R-BLO-2 (2026-12-28):** verifier symmetric `S` block extended with value-upper and particular-subadditivity checks plus a profile-multiset symmetry check; note's [O4] mutation threshold updated to `>=3`.

## Ledger

**Question:** Independent audit of the `B = L` log-close rivals near-period orbit note (milestone 2, `epsilon = 1/20`): exact statements/proofs, imported facts, verifier non-vacuity, ledger/evidence, docs integrity.

**Result:** Audit PASS with repairs R-BLO-1 (D bound sharpened `>=1` to `>=2`) and R-BLO-2 (symmetric verifier gaps closed). No claim of Family I emptiness, milestone completion, general lower bound, or Lean proof. Verifier: `OK: 3844820 checks`; `--mutate`: `MUTATION FAIL`.

**Epistemic class:** Audit of a proved (elementary) research note plus finite verifier; not Lean-checked. Repairs are mathematical/verifier tightenings, not label upgrades.

**Assumptions:** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon = 1/20`; `lambda = 14/15`; `L >= 2`; non-SEP* B=L pair as in Family I; `g,S` primitive (subset of `P_L`).

**Evidence:** `verify_506_bl_logclose_orbit.py` (`OK`, `--mutate` fails); `scripts/check-research-docs.py` (passes); 21 mutation runs recorded above.

**Failed approaches:** Tighten-by-1 mutations for the value-upper and tau bounds pass on the sampled suite (slack ~2-3); gross operator flips fail. No production code change needed beyond R-BLO-1/2.

**Recommended next packet:** Use the (sharpened) orbit constraint together with the polarization to bound how many orbit points can be close, or constrain which near-periods `delta`/`gcd(L,delta)` can occur in a non-SEP* pair.

**Branch:** `research/506-s51-m2contestblresidualaudit-20261228`
**Commit:** (this commit)

Overall for merge into `optimal-noisy`: **PASS with repairs**
