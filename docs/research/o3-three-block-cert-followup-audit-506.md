# Audit: O3 three-block certificate follow-up (#506 M2, exactly `epsilon = 1/20`)

Status: independent audit note. 2026-12-31, written against `origin/optimal-noisy`.
Audits packet `research/506-s51-o3-three-block-cert-followup-20261231`
(commit `8c95c59b8e284276c8bc419c860bf5b62613da52`), which is one commit on top
of `origin/optimal-noisy` tip `6950bc2d8` at audit time. No M2 closure claim.
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Verdict

**PASS** (packet claims/evidence match this audit's independent checks; no
closure/overclaim found).

## What was checked

1. **Scope lock / no overclaim.** The packet is scoped to #506 M2 only
   (`epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre
   truths of unknown length `h>=L>=2`, branching allowed, `n` iid uniform-start
   oriented reads of common length `L`, estimator gets neither `h` nor `B`,
   target `N_A <= C N*(B,L,delta)`, `0<delta<=1/8`, worst-case `O(nL)`). It
   states "No M2 closure / no general lower bound", "not audited; not
   Lean-checked", "no leaf label is changed, no merged note is edited, and
   milestone 2 is not claimed", and includes an explicit "What this does not
   claim" section. It does not claim `C_506(1000)` membership of `O3a*`.
   No closure/other-rate/general-lower-bound claim found.

2. **Original verifier run (from worktree root).**
   - `python3 -I docs/research/verify_506_o3_three_block_cert_followup.py`
     => PASS (`[W][C][E][L] OK`, exit 0).
   - `python3 -I docs/research/verify_506_o3_three_block_cert_followup.py --mutate`
     => expected FAIL (all 4 blocks caught: W,C,E,L).

3. **Independent reconstruction (audit verifier).** The audit verifier
   (`docs/research/verify_506_o3_three_block_cert_followup_audit.py`) rebuilds
   `O3a*` from the stated seed/construction and independently confirms:
   - parameters `L=1000, h=7000, k_S=39, (b1,b2,b3)=(13,13,13)`,
     centred starts `(94,444,794)`, variant columns `(100,450,800)`,
     named anchors `(2000,3500,5000)`, stranger start `905`;
   - `O3a*` primitive, `F* = O3a*[0,999) = F` (O3a window), exactly 26
     positions changed by the stranger-anchor edit (the 39 formula positions
     are set; 13 already equal `F`);
   - `c_{O3a*}(F*) = 1`; min `k_S`-mer count of `F*` is >= 3;
   - named near-copy windows at 2000/3500/5000 differ from `F*` only at
     100/450/800 respectively and each has count 1;
   - centred pattern `P_centred = {(0,F*[94,107)), (350,F*[444,457)), (700,F*[794,807))}`
     has count 2 with anchors `{94,999}` in pattern coordinates (equivalently
     window starts 0 and 905); the stranger window at 905 matches the centred
     pattern and agrees at variant columns 100/450/800.

4. **Explicit certificate.** Independent check confirms
   `P_cert = {(0,F*[100,113)), (350,F*[450,463)), (700,F*[800,813))}` has
   `c_{O3a*}(P_cert)=1` and excludes the three named near-copies. This is a
   valid 3-block one-per-column sub-pattern covering `a1,a2,a3`.

5. **Exhaustive census.** Independent exhaustive enumeration over all positive
   splits `b1+b2+b3=39` and all contiguous one-per-column placements
   (`s_i <= a_i <= s_i+b_i-1`, disjoint, in order, inside `[0,lambda)`) gives:
   total `749398 = C(39+2,5) = C(41,5)`, certificates `748936`, failures `462`.
   Every failure has count exactly 2 and anchor set `{s1, 905+s1}` (the
   stranger-window collision). The centred placement
   `(13,13,13,94,444,794)` is among the failures. This matches the packet's
   claim exactly.

6. **Imported-lemma scope check.** The census restriction to one-per-column
   placements is justified by Lemma 1(3) of
   [o3-variant-column-coverage-constraint-506.md](o3-variant-column-coverage-constraint-506.md)
   (imported, proved there): for an O3-type window and 3 contiguous blocks of
   total length `k <= beta` (`39 <= 350` here), any certificate must cover
   `a1,a2,a3` in order, one per block. The source note exists and states this
   lemma. Lemma C2 (certificate monotonicity/property) is imported from
   [two-block-certificates-506.md](two-block-certificates-506.md) as cited.
   The O3a*/centred-failure construction is imported from
   [bl-balanced-o3-family-obstruction-506.md](bl-balanced-o3-family-obstruction-506.md);
   the audit independently reproduced the construction and the obstruction
   note's explicit 26-position edit list matches.

7. **Links / files.** Packet note and verifier exist; all relative note links
   named by the packet resolve from `docs/research/`.

## Minor observations (non-blocking)

- The note's "26 deterministic edits" is a net-change count (39 formula
  positions are assigned; 13 already equal `F`); the audit confirms 26 actual
  changes. Consistent.
- "Anchors `94` and `999` in pattern coordinates (equivalently window starts
  `0` and `905`)" is informal but unambiguous; the verifier/audit use explicit
  anchor coordinates.
- The exhaustive census is for total length exactly `k_S=39` contiguous
  3-block one-per-column placements, as stated; it does not claim coverage of
  smaller total lengths or non-contiguous patterns.

## Evidence

- `python3 -I docs/research/verify_506_o3_three_block_cert_followup.py` (PASS)
- `python3 -I docs/research/verify_506_o3_three_block_cert_followup.py --mutate` (expected FAIL, 4/4 blocks)
- `python3 -I docs/research/verify_506_o3_three_block_cert_followup_audit.py` (PASS)
- `python3 scripts/check-research-docs.py` (PASS)

## Ledger

- **Question.** Is the O3 three-block cert follow-up packet (`8c95c59b8`) sound
  as a scoped finite-checked/cited note?
- **Result.** PASS. The explicit `O3a*` witness, centred-pattern failure,
  explicit alternative certificate, and exhaustive one-per-column census are
  independently reproduced. Scope/hedges are appropriate; no M2 closure or
  general lower-bound claim.
- **Epistemic class.** Independent finite recomputation + source-link/scope
  audit. No Lean proof, no M2 closure.
- **Assumptions.** #506 M2 scope lock only (`epsilon=1/20`); packet's cited
  imported lemmas (C2, O3-type coverage necessity, O3a* source construction)
  are accepted as cited/imported, with existence/statement spot-checked.
- **Evidence.** Commands above; audit verifier in this directory.
- **Failed approaches.** None needed; no discrepancy found.
- **Recommended next packet.** Per packet recommendation: (a) check/prove-
  disprove `O3a* in C_506(1000)` under compacted BEST/witness conditions, or
  (b) find a syntactic O3-type subfamily stronger than raw O3 that rules out
  stranger anchors for some 3-block choice and certify/obstruct it on an
  explicit instance.
- **Branch/commit.** `audit/506-s51-o3-three-block-cert-followup-20261231` / see
  git log on this branch.
