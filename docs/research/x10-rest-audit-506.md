# Independent audit of `x10-rest-506.md`: the `U ∩ H_SING16` witness and its `E_16^c` claim (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4/O5)

Status: **independent audit; the `E_16^c` half of Theorem 1 is FAIL (the witness is in `E_16`), the rest of the witness is PASS. Not Lean-checked. No milestone completion, no general lower bound.** Session 50, 2026-12-14, branch `research/506-s50-x10restaudit-20261214`, based on `origin/research/506-s50-x10rest-20261214` at `4b1d9231` (which is based on `origin/optimal-noisy` at `377a2caa`; `origin/optimal-noisy` merged in, already up to date). I wrote none of the audited note.

Audited: [x10-rest-506.md](x10-rest-506.md) and [verify_506_x10_rest.py](verify_506_x10_rest.py) at `4b1d9231`. My own exact verifier: [verify_506_x10_rest_audit.py](verify_506_x10_rest_audit.py) (standard library and `fractions.Fraction` only; exact integer/`Fraction` arithmetic; no floating point in any decision or printed value; 47 recorded checks, of which 1 is a deliberate FAIL of the note's claim).

Labels: **PASS** (claim verified), **PASS with repair** (claim true after a stated correction), **FAIL** (claim false as stated), **proved here** (argument in this note), **verified finite** (exact bounded computation; evidence for the instance only).

## Summary verdicts

| Item | Verdict |
|---|---|
| `S` primitive, own-length fibre a singleton (I-SPEC) | **PASS** |
| `S in SING`, counts `C=1, A=30, D=1` | **PASS** |
| `k*(S) = 16` (`H^(16)` holds, `H^(15)` fails) | **PASS** |
| `S notin A` (`R1mult` fails at `A^8`; `H_V`, `H_ACAG^bal`, `A_dag`, `NP1-home` vacuous at `L = 32`) | **PASS** |
| `S in U ∩ H_SING16` | **PASS** |
| `Phi_16(S) >= 2`, hence `S notin E_16` | **FAIL** (exactly `Phi_16(S) = 1`; `S in E_16`) |
| `S in U ∩ H_SING16 ∩ E_16^c` (Theorem 1) | **FAIL** (the `E_16^c` part is false) |
| "singleton-fibre via primitivity" is a valid argument | **PASS** |
| `L = 32` inside the scope of every imported statement used | **PASS** (with the exact scope reading below) |
| Note claims no more than the imports give (H_SING16 only `L >= 17`; `P \ E_16`, `T_16 \ E_16` open) | **FAIL** on one clause: "certifies the part of `U \ E_16` inside `H^(16)`"; the slice certificate on `H_SING16` itself and the "open" statements are **PASS** |

The single substantive defect: the witness is in `E_16`, so it does not witness the remainder piece `U \ E_16` inside `H^(16)`. Everything else the note checks about the witness is correct, and `U ∩ H_SING16` *is* nonempty at `L = 32` (the weak half of Theorem 1 stands).

## 1. The core defect: `Phi_16(S) = 1`, so `S in E_16`

The audited note's Lemma 1.1 item 4 argues: `G_16(D_16(S))` has a single branch vertex `A^15` with `indeg = outdeg = 2`, whose two excursions are not cyclically equal; "so `G_16` has at least two Eulerian circuits up to rotation, i.e. `Phi_16(S) >= 2`; hence `S notin E_16`."

This inference is **false**. An Eulerian circuit of a directed graph is a *cyclic* object; with exactly two excursions `P` and `D`, the two linear orders `P D` and `D P` are rotations of one another and hence the *same* circuit up to rotation. The correct count is one, not two.

This is exactly the content of **Lemma 2.2 of [x10-remainder-506.md](x10-remainder-506.md)** (imported audited): *if the `u`-excursions of `C` consist of `m >= 1` copies of one block `P` and at most one further block `D`, then `C` is the unique Eulerian circuit up to rotation.* Here the two excursions are one copy of `P` (one of them) plus one `D` (the other), i.e. `m = 1`. The condition **is** satisfied. The audited note asserts Lemma 2.2 "does not apply because the two excursions are different blocks, not `m` copies of one block plus at most one other"; with `m = 1` that assertion is wrong.

**Exact computation (verified finite, in [verify_506_x10_rest_audit.py](verify_506_x10_rest_audit.py)).** For `S = C A^15 D A^15`, `G_16` has `32` distinct edges (all 16-windows distinct), one branch vertex `A^15` with `outdeg = 2`, every other vertex `outdeg = indeg = 1`. Then

* BEST theorem: `Phi_16 = t_w(G) prod_v (outdeg(v)-1)! / prod_e mult(e)!`. Here `prod_e mult(e)! = 1` (all edges distinct), `prod_v (outdeg(v)-1)! = 1! = 1`, and the directed arborescence count rooted at `A^15` by the Matrix-Tree theorem (exact `Fraction` determinant of the reduced Laplacian) is `t_w = 1`. Hence `Phi_16 = 1`.
* Brute-force enumeration of Eulerian circuits up to rotation over all `32` starting edges gives exactly `1` circuit. The two counts agree: **`Phi_16(S) = 1`**.

Since `E_16 = {S in H_10 : L >= 16 and G_16(D_16(S)) has exactly one Eulerian circuit up to rotation}` ([x10-t16-506.md](x10-t16-506.md) Section 2), `S in E_16`. Therefore `S` is **not** in `E_16^c`, and Theorem 1 as stated (`S in U ∩ H_SING16 ∩ E_16^c`) is **false**.

## 2. What does stand: `S in U ∩ H_SING16`

The membership checks other than `E_16` are correct (all re-verified exactly):

* **Primitive, fibre singleton.** `S` has no proper period (`S[0] = C != D = S[16]` rules out period `16`, and `32`'s other divisors fail likewise); all `32` cyclic `32`-windows are distinct. At `h = L` the own-length `L`-spectrum fibre of a primitive word is its rotation class (I-SPEC), so the fibre is a singleton. "Singleton-fibre via primitivity" is a **valid** argument, and I also checked the fibre directly (distinct `L`-windows), so it is not merely assumed.
* **`SING`.** Letter counts `C = 1`, `A = 30`, `D = 1`; a letter of multiplicity `1` exists. Hence `S in SUPERLIN` (via `SING`).
* **`k* = 16`.** All `32` cyclic `16`-windows are distinct (`H^(16)`), and the `15`-window `A^15` occurs at starts `1` and `17` (`H^(15)` fails); by monotonicity `k*(S) = 16`.
* **`S in H_SING16`.** `H_SING16 = SING ∩ H^(16)`, both hold.
* **`S notin A`.** On `G_9(D_9(S))` the `8`-mer `A^8` has two non-loop out-edges (`A^8 C`, `A^8 D`), so `R1mult` fails and `S notin H_R1`. At `L = 32`: `H_V` needs `L >= 100` (its `L <= 9` part is empty), `H_ACAG^bal` needs `L >= 1600`, `A_dag` is defined only for `400 <= L <= 4^9`, `NP1-home` only for `L >= 2000`; all are vacuous, so `A = H_R1` at `L = 32` and `S notin A`. `S notin NP1-home` as well (empty).
* **`S in U`.** `U = {k* >= 16} ∩ (SUPERLIN \ [NP1-home u A])`: `k* = 16 >= 16`, `SUPERLIN` holds, `NP1-home` and `A` do not. Hence `S in U`.

So **`U ∩ H_SING16` is nonempty at `L = 32`**: this existential statement is proved by the explicit witness `S`. That is a genuine (if modest) fact, and it does settle the literal sub-question "`U ∩ H_SING16` nonempty?" that the gap map records as not known. But because `S in E_16`, the witness lies in the already-decoded `E_16` branch, and it does **not** establish that `U ∩ H_SING16 ∩ E_16^c` (the part of the remainder piece `U \ E_16` inside `H^(16)`) is nonempty.

## 3. Scope of the imports at `L = 32`

`L = 32` lies in the scope of exactly the two anchor statements the note uses, and outside the scope of the class definitions it correctly treats as vacuous:

* **Theorem A** of [x10-anchor-506.md](x10-anchor-506.md) `(P-complete)` on `H_SING16`: proved for `L >= 17` (re-audited PASS, repair R-A8). `32 >= 17`: **applies**. `S in H_SING16`, so `ANCHOR` does decode `S` (this is true whether or not `S in E_16`).
* **Theorem A'** of the same note, slice `(P-sound)` on `H^(16)`: proved for `L >= 16`. `32 >= 16` and `S in H^(16)`: **applies**.
* `H_V` (`L >= 100`), `H_ACAG^bal` (`L >= 1600`), `A_dag` (`400 <= L <= 4^9`), `NP1-home` (`L >= 2000`): **not applicable at `L = 32`**, which is exactly what the note uses (they are empty, so they do not obstruct `S notin A`). The `L >= 400` threshold is the range of `RES`, and `SHORT` (tag 10) covers `L < 400`; the note does not invoke either, and does not need to.

The note says `L = 16` is refuted for Theorem A and `2 <= L <= 15` cannot pass the chain check; both are consistent with the anchor note's Remark 3.7 / repair R-A1. No import is used outside its scope. **PASS.**

## 4. Does the note claim more than the imports give?

* `H_SING16` slice certificate: `(P-complete)` at `N_q = 4L(u+2) <= 6 x 10^8 N*` is Theorem A; `(P-sound)` at absolute `C_0` is Theorem A' on `H^(16) ⊃ H_SING16`. This is an accurate restatement of the imports at `L >= 17`. **PASS.**
* `P \ E_16` and `T_16 \ E_16` stated **OPEN**: accurate. **PASS.**
* The clause "Since `U ∩ H_SING16` is nonempty (Theorem 1), this certifies the part of `U \ E_16` inside `H^(16)`" (Corollary 2 and the ledger) is **FAIL**: the part of `U \ E_16` inside `H^(16)` is `U ∩ H_SING16 ∩ E_16^c`, and the only witness offered is in `E_16`, so no nonempty subset of it is certified. The `H_SING16` certificate does cover `U ∩ H_SING16`, but `U ∩ H_SING16` is not contained in `U \ E_16`.

## 5. Exact repairs

1. **Lemma 1.1 item 4 / Theorem 1 / Section 2 / Section 5 / Section 6 / ledger.** Replace "`Phi_16(S) >= 2`, hence `S notin E_16`" by the computed fact **`Phi_16(S) = 1`, hence `S in E_16`** (BEST theorem with `t_w = 1`, `prod (outdeg-1)! = 1`, `prod mult! = 1`; brute-force circuit count `1`). Restate Theorem 1 as: `S in U ∩ H_SING16 ∩ E_16`, so `U ∩ H_SING16` is nonempty. Delete the `E_16^c` conclusion, the "`S in U \ E_16`" line, and the "certifies the part of `U \ E_16` inside `H^(16)`" clause (Corollary 2 and ledger); keep "`H_SING16` (hence `U ∩ H_SING16`) is decoded by `ANCHOR`" (true by Theorem A since `S in H_SING16`).
2. **Lemma 2.2 applicability (proof text, line 50).** Delete the sentence that Lemma 2.2 does not apply. With `m = 1` copy of one excursion plus the other excursion, Lemma 2.2 applies and gives uniqueness, matching `Phi_16 = 1`.
3. **Verifier [W] (lines 136-138).** Replace the two `cyclic_eq` checks that conclude `Phi_16 >= 2` / `not E_16` by an exact `Phi_16` computation (BEST or brute force) asserting `Phi_16 == 1` and `S in E_16`. The present checks test only that the excursions are not cyclically equal, which does not imply `Phi_16 >= 2`.
4. The slice-certificate statements on `H_SING16` and the `P \ E_16` / `T_16 \ E_16` "open" statements need no repair.

I do not apply these as edits to the audited note here: repair 1 changes the note's main conclusion (a research decision for its author), not a local slip, so it is reported rather than silently rewritten. The gap map records the exact finding.

## 6. Is the intended conclusion achievable?

`E_16^c ∩ H^(16)` is nonempty but sparse: at `L = 17` over the binary alphabet, of the `131070` primitive words in `H^(16)` exactly `17` have `Phi_16 >= 2` (verified finite). None of those `17` is simultaneously `SING`, `k* = 16` and `not H_R1`. So an `E_16^c` witness in `U ∩ H_SING16` may exist at some `L`, but it is not the exhibited `S` and is not found by a short search; whether `U ∩ H_SING16 ∩ E_16^c` is nonempty is **open**. This is a bounded computation over binary words, evidence only, not a proof about the DNA alphabet or general `L`.

## 7. Honesty: proved vs checked

* **Proved here (exact):** `S in U ∩ H_SING16`; `Phi_16(S) = 1` and `S in E_16` (BEST theorem, exact `Fraction` determinant, plus brute-force enumeration).
* **Verified finite:** the `L = 17` binary census of `E_16^c ∩ H^(16)` (`17` of `131070`).
* **Open:** nonemptiness of `U ∩ H_SING16 ∩ E_16^c`; `P \ E_16`; `T_16 \ E_16`; full `(P-sound)` for `B > L`.
* **Not claimed:** any decoder, any general lower bound, any milestone completion.

## Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, gap-map leaves O4/O5: is the witness `S = C A^15 D A^15` really in `U ∩ H_SING16 ∩ E_16^c` at `L = 32`, and are all its membership claims and import scopes correct?
- **Result.** `S in U ∩ H_SING16` is correct (so `U ∩ H_SING16` is nonempty at `L = 32`), but `S in E_16` (`Phi_16(S) = 1` exactly), so the `E_16^c` claim of Theorem 1 is **false**. The proof's step "two non-cyclically-equal excursions => `Phi_16 >= 2`" is invalid; Lemma 2.2 applies with `m = 1` and predicts uniqueness. Import scopes at `L = 32` are correct. One over-claim: "certifies the part of `U \ E_16` inside `H^(16)`" is not supported.
- **Epistemic class.** Independent audit note: exact finite verification plus a short analytical disproof of the `E_16^c` step; imports are audited notes at their scopes. Not Lean-checked.
- **Assumptions.** Exactly `eps = 1/20`; scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `h = L` (`B = L`) slice; the audited definitions of [x10-decoder-half-506.md](x10-decoder-half-506.md), [x10-t16-506.md](x10-t16-506.md), [x10-anchor-506.md](x10-anchor-506.md), [x10-remainder-506.md](x10-remainder-506.md).
- **Evidence.** [verify_506_x10_rest_audit.py](verify_506_x10_rest_audit.py) (47 recorded checks; the single FAIL is the note's `Phi_16 >= 2` claim; BEST and brute force agree at `Phi_16 = 1`); the `L = 17` binary census in Section 6.
- **Failed approaches.** Trusting "non-cyclically-equal excursions => at least two circuits": refuted here (the two orders are rotations). Searching for an alternative `E_16^c` witness in `U ∩ H_SING16` by random and small-exhaustive binary search: not found.
- **Recommended next packet.** (a) Author repair of the note per Section 5, or a targeted search over the DNA alphabet at `L = 32..400` for a word in `U ∩ H_SING16 ∩ E_16^c` (or a proof that `H_SING16 ∩ U ⊆ E_16`). (b) Independently, `P \ E_16` slice `(P-sound)` and `T_16 \ E_16` (a statistic outside the C1/C2/CL families).
- **Branch and commit.** `research/506-s50-x10restaudit-20261214`, based on `origin/research/506-s50-x10rest-20261214` at `4b1d9231` with `origin/optimal-noisy` (`377a2caa`) merged in; signed commits per AGENTS.md, pushed to `origin`.

## Repair record (2026-12-14, appended; verdicts above unchanged)

The author branch `research/506-s50-x10restfix-20261214` repaired [x10-rest-506.md](x10-rest-506.md) per Section 5 of this audit. This record is appended; the Summary verdicts, Sections 1-7 and the Ledger above are left unedited and the **FAIL** on the `E_16^c` half of Theorem 1 stands as the audit's verdict on the audited revision `4b1d9231`.

What was repaired (verified on the repair branch by [verify_506_x10_rest.py](verify_506_x10_rest.py), 41 exact checks):

1. A dated repair notice at the top of the note withdraws the `E_16^c` claim.
2. Lemma 1.1 item 4 and Theorem 1 now state `Phi_16(S) = 1` (BEST theorem and brute force agree), hence `S in E_16`; Theorem 1 is `S in U ∩ H_SING16 ∩ E_16`.
3. The sentence asserting that Lemma 2.2 does not apply is deleted; the note now records Lemma 2.2 with `m = 1` as the explanation of `Phi_16(S) = 1`.
4. The clause "certifies the part of `U \ E_16` inside `H^(16)`" is withdrawn from Corollary 2 and from the ledger; the `H_SING16` slice certificate itself is unchanged (it remains a valid imported audited statement).
5. Verifier block [W] now computes `Phi_16` exactly by the BEST theorem (Matrix-Tree `t_w = 1`) and by brute-force circuit enumeration, asserting `Phi_16 == 1` and `S in E_16` instead of concluding `Phi_16 >= 2` from non-cyclically-equal excursions.

The follow-up note [x10-rest-fix-506.md](x10-rest-fix-506.md) (exact verifier [verify_506_x10_rest_fix.py](verify_506_x10_rest_fix.py), 64 checks) also answers the open question in Section 6 and in the recommended next packet: the explicit word `C A^15 G A^16` (`L = 33`) lies in `U ∩ H_SING16 ∩ E_16^c` with `Phi_16 = 2` (BEST and brute force agree), so the inclusion `H_SING16 ∩ U ⊆ E_16` is false. This is below the `L >= 400` range of `RES`; at `L >= 400` no witness was found (the scaled family tried lies in `A_dag`), so `U ∩ H_SING16 ∩ E_16^c` at `L >= 400` remains open.
