# Independent audit of `x10-big-e16-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit: all finite claims of the audited note reproduce
exactly on my own code; the witness `W` at `L = 435` is confirmed in
`U ∩ H_SING16 ∩ E_16^c`, and the second instance at `L = 441` is confirmed
(`Phi_16 = 5`). No mathematical error was found in the audited note or its
verifier. The result is finite evidence only: no infinite family, no decoder
consequence, and O4/O5 stay OPEN in the gap map.**

Audited subject: [x10-big-e16-506.md](x10-big-e16-506.md) and its verifier
[verify_506_x10_big_e16.py](verify_506_x10_big_e16.py), on branch
`research/506-s50-x10bigaudit-20261215` (this branch), based on
`origin/research/506-s50-x10big-20261214` at `ff5363d0` with
`origin/optimal-noisy` merged in.

Auditor: this packet (Otto Jung, `otto.jung@vauplace.com`). I wrote none of
the audited material; this verifier is my own code and does not reuse the
branch's verifier.

## 0. Summary of verdicts (PASS / PASS with repair / FAIL per item)

| Item | Verdict | What was decided |
|------|---------|------------------|
| `U` full definition | PASS | `U = {k* >= 16} ∩ (SUPERLIN \ [NP1-home ∪ A])`, `A = (H_V ∪ H_ACAG^bal) ∪ A_dag ∪ H_R1`; checked for both words |
| `H_SING16` | PASS | `SING ∩ H^(16)`; both words in it (`k* = 16`) |
| `H^(k)` / `k*` | PASS | H^(16) holds, H^(15) fails, k* = 16 (432 distinct 15-windows) |
| `SING` | PASS | T has multiplicity 1 |
| `H_R1` / `R1mult` | PASS | R1mult fails (96 bad 8-mer vertices at L=435), so not H_R1 |
| `H_V` | PASS | `H_V ⊆ H_R1` under the audited multiplicity reading; not H_R1 ⇒ not H_V |
| `H_ACAG^bal` | PASS | Vacuous at L = 435, 441 (defined L >= 1600) |
| `NP1-home` | PASS | Vacuous at L = 435, 441 (defined L >= 2000) |
| `A_dag` / `W(.)` | PASS | Existence-based admission; all 163 unique 9-mers have exact W > 1/20; min W = 5668322603/103680000000 at GCAAAAGAG |
| `E_16` / `Phi_16` | PASS | Phi_16 = 2 at L = 435, Phi_16 = 5 at L = 441 (my DIRECT Eulerian enumeration; matches branch's BEST+Matrix-Tree) |
| Witness conclusion | PASS | W ∈ U ∩ H_SING16 ∩ E_16^c at L = 435; W2 ∈ same at L = 441 |
| Refuted inclusions | PASS | H_SING16 ∩ U ⊆ E_16 is FALSE; ⊆ E_16 ∪ A_dag is FALSE |
| Gap map honesty | PASS | O4/O5 correctly left OPEN; result recorded as unaudited finite evidence; no decoder consequence claimed |
| Overall | **PASS** | All finite claims reproduce exactly; no error found |

## 1. Method

I wrote my own verifier,
`docs/research/verify_506_x10_big_e16_audit.py`, from scratch. It does not
reuse the branch's `verify_506_x10_big_e16.py`. It uses standard library and
`fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness;
no floating point in any decision.

For each witness word it decides:

* **[W]** length, DNA letters, exact counts, `SING`, primitivity
* **[Hk]** `H^(16)` holds, `H^(15)` fails, `k* = 16`
* **[R1]** `R1mult` fails (not `H_R1`)
* **[D]** `A_dag` exclusion: existence-based admission (some unique 9-mer with
  `W(a) <= 1/20`); for every unique 9-mer `a`, exact `W(a) = sum_{x != a}
  mult(x) * 60^{-d(x,a)}` over the distinct 9-mer types; all `> 1/20`
* **[P]** `Phi_16` by **direct enumeration of Eulerian circuits of `G_16`
  up to rotation** — a different method from the branch's BEST + Matrix-Tree
  computation. Hierholzer-style DFS fixing the first edge (to quotient by
  rotation), counting edge sequences using every edge exactly once and
  returning to the start vertex.
* **[C]** scope: `A_dag` defined (`400 <= L <= 4^9`); `H_ACAG^bal` and
  `NP1-home` vacuous; `H_V ⊆ H_R1`; `SUPERLIN` via `SING`; full `U`
  definition checked.
* **[E]** conclusion: in `U ∩ H_SING16 ∩ E_16^c` iff all of the above hold.

## 2. Per-item audit details

### Witness W at L = 435 (counts A:323 G:79 C:32 T:1)

* Length 435, DNA over {A,C,G,T}: confirmed.
* Counts exactly A:323 G:79 C:32 T:1: confirmed.
* `SING`: T multiplicity 1: confirmed.
* Primitivity: confirmed (no proper cyclic period).
* `H^(16)`: all 435 cyclic 16-windows distinct: confirmed.
* `H^(15)` fails: exactly 432 distinct 15-windows: confirmed.
* `k* = 16`: confirmed (min over k in [9, L] with distinct k-windows).
* `R1mult`: fails — 96 distinct 8-mer vertices have non-loop out-multiplicity
  > 1: confirmed. Hence not `H_R1`; and `H_V ⊆ H_R1` so not `H_V`.
* `A_dag`: 163 unique 9-mers occur exactly once. For each, exact `W(a)`
  computed with `Fraction` arithmetic. No unique 9-mer has `W <= 1/20`.
  Minimum: `W_min = 5668322603/103680000000 ≈ 0.0546713214` at
  `a = GCAAAAGAG`. Second smallest: `4592500902631/83980800000000`.
  Confirmed: `W notin A_dag`.
* `H_ACAG^bal`: vacuous at L = 435 (< 1600): confirmed.
* `NP1-home`: vacuous at L = 435 (< 2000): confirmed.
* `Phi_16` by direct Eulerian enumeration: **2**. The graph `G_16` has
  distinct edges (H^(16)), exactly three branch vertices each with
  indeg = outdeg = 2, and `prod_v (outdeg(v)-1)! = 1`. Direct enumeration
  of Eulerian circuits up to rotation gives exactly 2 circuits. Hence
  `Phi_16 = 2 != 1`, so `W notin E_16`. This matches the branch's
  BEST + Matrix-Tree result (`t_w = 2`, `Phi_16 = 2`), independently
  confirmed by a different method.
* Full `U` definition: `k* = 16 >= 16`, `SUPERLIN` via `SING`, not in
  `NP1-home` (vacuous), not in `A` (not `H_R1`, not `A_dag`,
  `H_ACAG^bal`/`NP1-home` vacuous, `H_V ⊆ H_R1`): confirmed `W in U`.
* Conclusion: `W in U ∩ H_SING16 ∩ E_16^c` at L = 435: confirmed.
* Hence `H_SING16 ∩ U ⊆ E_16` is **FALSE** at L = 435, and so is
  `H_SING16 ∩ U ⊆ E_16 ∪ A_dag`.

### Witness W2 at L = 441 (counts A:328 G:79 C:33 T:1)

* All memberships confirmed identically: `SING`, primitive, `H^(16)`, `H^(15)`
  fails, `k* = 16`, `R1mult` fails, not `H_R1`, not `A_dag` (min
  `W = 76146736511/1399680000000 ≈ 0.0544029610 > 1/20`), `H_ACAG^bal` and
  `NP1-home` vacuous.
* `Phi_16` by direct Eulerian enumeration: **5**, so `W2 notin E_16`.
  Matches the branch's BEST + Matrix-Tree result (`Phi_16 = 5`).
* Conclusion: `W2 in U ∩ H_SING16 ∩ E_16^c` at L = 441: confirmed.

## 3. Cross-check against the branch's verifier

The branch's `verify_506_x10_big_e16.py` (45 checks) also passes and prints
the same values:
* W435: min W = 5668322603/103680000000 ≈ 0.0546713214 at GCAAAAGAG;
  Phi_16 = 2 (BEST, t_w = 2 by Matrix-Tree; pairing enumeration 2 of 8
  single cycles).
* W441: min W = 76146736511/1399680000000 ≈ 0.0544029610; Phi_16 = 5.

My independent verifier reproduces every recorded value exactly. No
discrepancy was found. Two cosmetic observations in the branch verifier
(not mathematical errors, no repair required): (i) a dead `arborescence_count`
helper that returns `None` and is never called; (ii) a comment on
`arborescence_to_root` describing the opposite arborescence orientation
from what the matrix computes. Neither affects any decision.

## 4. What the result means for the decoder's coverage at L >= 400

The audited note establishes, at **explicit lengths** `L = 435` and
`L = 441` (both in `400 <= L <= 4^9`, where `A_dag` is live):

* `U ∩ H_SING16 ∩ E_16^c` is **nonempty** — an explicit DNA word `W`
  (and a second `W2`) is a member.
* `H_SING16 ∩ U ⊆ E_16` is **false** (refuted by explicit counterexample).
* `H_SING16 ∩ U ⊆ E_16 ∪ A_dag` is **false** (refuted; W is outside
  `A_dag` and outside `E_16`).

**Coverage consequence:** The part `U ∩ H_SING16 ∩ E_16^c` of the
`X10'` decoder remainder at `L >= 400` is now known to be nonempty and
needs a certificate — but this note proves no decoder, gives no
`(P-sound)` or `(P-complete)` statement for it, and constructs no infinite
family. Specifically left untouched: `T_16 \ E_16`, `P \ E_16`,
`U \ E_16`, and the full `(P-sound)` for `B > L`. The gap map's O4 and O5
leaves correctly stay **OPEN**.

Epistemic class: exact finite verification (47 checks in my verifier, 45 in
the branch's, all agreeing). The search that found W is heuristic evidence,
not a proof method. No general lower bound, no milestone completion, no
infinite family is claimed.

## 5. Gap map honesty

The `m2-gap-map-506.md` O4 section (item E22) records the x10-big-e16 result
as "Explicit L >= 400 instance, verified finite (2026-12-14, X10' big-E_16
packet, unaudited)" and correctly concludes "O4 stays **OPEN** as a leaf."
The O5 section (item E23) likewise leaves O5 OPEN. Both entries:

* correctly state the result is **unaudited** at the time of the gap map's
  writing (this audit now supplies that independent audit);
* correctly state that **no family for infinitely many L is given**;
* correctly state that **no decoder consequence follows**;
* correctly leave O4/O5 **OPEN** as leaves.

The gap map records are **honest**: they neither overclaim the witness as
a decoder closure nor hide its existence. This audit's verification of the
finite computations does not change the O4/O5 labels — an explicit instance
outside `E_16` does not close the remainder, which requires a decoder with
a certificate on all of `T_16 \ E_16`, `P \ E_16`, `U \ E_16` at `L >= 400`
plus `(P-sound)` for `B > L`.

## 6. Repairs applied

No mathematical repair to the audited note or verifier is required: all
claims reproduce exactly. As a small cross-reference repair on this branch,
the merge of `origin/optimal-noisy` into `research/506-s50-x10bigaudit-20261215`
resolved the `m2-gap-map-506.md` O5 conflict by retaining both the unaudited
x10-big-e16 entry (now cross-referencing this audit) and the audited
x10-pe16 break-rate entry, with O5 left OPEN.

## Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, gap-map leaves
  O4/O5: is `U ∩ H_SING16 ∩ E_16^c` nonempty at `L >= 400`, and do
  `H_SING16 ∩ U ⊆ E_16` or `⊆ E_16 ∪ A_dag` hold?
- **Result.** Yes at explicit lengths: `W` (`L = 435`, counts A:323 G:79
  C:32 T:1) and `W2` (`L = 441`, counts A:328 G:79 C:33 T:1) are both in
  `U ∩ H_SING16 ∩ E_16^c`, confirmed by independent exact computation
  (47 checks). `k* = 16`, `SING`, `H^(16)` holds / `H^(15)` fails,
  `R1mult` fails (not `H_R1`, hence not `H_V`), `A_dag` excluded exhaustively
  (min W = 5668322603/103680000000 > 1/20 at GCAAAAGAG),
  `Phi_16 = 2` at L = 435 and `Phi_16 = 5` at L = 441 (direct Eulerian
  enumeration, matching the branch's BEST + Matrix-Tree). Hence
  `H_SING16 ∩ U ⊆ E_16` and `⊆ E_16 ∪ A_dag` are both **false**. No
  infinite family is proved; no decoder consequence follows.
- **Epistemic class.** Exact finite verification by independent code
  (standard library + `Fraction`, no floating point in decisions). The
  witness search is heuristic evidence; the structural obstruction in the
  audited note's Section 3 is a proved combinatorial statement about one
  family. Not Lean-checked.
- **Assumptions.** Exactly `eps = 1/20`; scope lock of
  `joint-input-linear-goal-506.md`; `h = L` (`B = L`) slice; imported audited
  definitions of `x10-decoder-half-506.md`, `x10-t16-506.md`, and
  `full-read-bl-anchor-506.md`; `A_dag` existence-based admission and scope
  `400 <= L <= 4^9`.
- **Evidence.** `verify_506_x10_big_e16_audit.py` (47 checks, all passing,
  DIRECT Eulerian enumeration for Phi_16) and the branch's
  `verify_506_x10_big_e16.py` (45 checks, all passing, BEST + Matrix-Tree);
  both reproduce identical values.
- **Failed approaches.** (In the audited note's Section 3:) all-gaps-`>= 9`
  A-run family (`H^(16)` collision); near-periodic seeds (`H^(16)`
  impossible); naive hill-climbing on minimum weight (plateau at 0.019);
  the scaled `W435` family (in `A_dag`). This audit found no failed
  approach of its own — every item it checked passed.
- **Recommended next packet.** (i) Turn the two instances into a family for
  infinitely many `L` (provable insertion/pumping preserving all
  memberships). (ii) `T_16 \ E_16`, `P \ E_16`, `U \ E_16` and slice
  `(P-sound)` at `L >= 400`. (iii) Full `(P-sound)` for `B > L`.
- **Branch and commit.** `research/506-s50-x10bigaudit-20261215`, based on
  `origin/research/506-s50-x10big-20261214` with `origin/optimal-noisy`
  merged; signed commits per AGENTS.md, pushed to
  `git@github.com:ottojung/assemblyp1.git`.
