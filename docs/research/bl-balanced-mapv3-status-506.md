# Bl-balanced map v3 status for #506 (epsilon = 1/20)

> **Status (synthesis).** Conservative post-v2 status synthesis; no new theorem,
> no closure claim, no leaf-label change, and no milestone-2 completion claim.
> Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
> (milestone 2 only, exactly `epsilon = 1/20`; primitive circular
> singleton own-length `L`-spectrum fibre truths of unknown length
> `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
> common length `L`; the estimator receives neither `h` nor `B`; target
> `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
> `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`
> including preprocessing and output).
> Base: `ab3cc3b58` on branch
> `research/506-s51-bl-balanced-mapv3-status-20261230`.
> This note is a status map; it does not modify any original note or the
> paper.

## 1. Method and authority

- The base facts are recomputed from the merged
> [list-completeness map v2](list-completeness-map-v2-506.md) and its
> audits ([review](list-completeness-map-v2-506-review.md),
> [audit copy](bl-balanced-listcompleteness-mapv2-audit-506.md)).
- Post-v2 merged research notes are read and their self-stated audit states
> are recorded. Where a note contradicts its own verifier or another note,
> the contradiction is recorded and the note is not used as authority for
> the contradicted claim.
- This synthesis does not re-derive every search packet in the post-v2
> range. The post-v2 range contains many targeted balanced/neartwin search
> packets; they are provenance only unless they change an open-set label or
> an audit state. The status-relevant packets are listed below.
- The mechanical verifier for this note is
> [verify_506_bl_balanced_mapv3_status.py](verify_506_bl_balanced_mapv3_status.py).

## 2. Baseline map v2: family, constants, open sets

| File | Type | Audit state | Exact result |
| --- | --- | --- | --- |
| [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) | map/synthesis | PASS with repairs R-V2-1..R-V2-10, R-MV2R-1, R-MV2-1; review [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md) | Fast family `k = 46`; reduced family `k = 39`; retired rows 16, 17, 18, 26, 28, 41, 43; optional `k = 34`; `C_LO(39) = 6.825 x 10^14`, `C_LO(46) = 8.05 x 10^14`; LO-F budget `0.8279 delta`; `U(a)`, `U(b)(n, delta)`, and Theorem M2-C in conditional form. |
| [bl-balanced-listcompleteness-mapv2-audit-506.md](bl-balanced-listcompleteness-mapv2-audit-506.md) | audit/synthesis copy | PASS with repairs R-V2-1..R-V2-10; review same | Applies the map v2 repairs; records gap-map edits G3/G4/G14; no new map fact. |
| [m2-uab-status-506.md](m2-uab-status-506.md) | bookkeeping snapshot | mechanical verifier | Conservative U(a)/U(b) status as of `e5986b8a`; no new theorem, no closure claim, no label change. |
| [m2-map-refresh-506.md](m2-map-refresh-506.md) | bookkeeping refresh | mechanical verifier | Records merges 731–736; no U(a)/U(b) label change. |
| [m2-uab-refresh2-506.md](m2-uab-refresh2-506.md) | bookkeeping refresh | mechanical verifier | Records merges 737–748; no U(a)/U(b) label change. |
| [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md) | status map (B=L balanced residual) | small exact research map; no Lean | Summarizes B=L equal-composition residual sub-cases; no open-set label change. |

Arithmetic recomputed for the reduced family at `k = 39` (all from the
merged map verifier and table):

| Quantity | Value |
| --- | --- |
| Fast family size | `46` |
| Reduced family size | `39` |
| Retired rows | `16, 17, 18, 26, 28, 41, 43` |
| Optional retired set | `k = 34` |
| `R(39)` | `79.5120` |
| `R(46)` | `80.9410` |
| `C_LO(39)` | `6.825 x 10^14` |
| `C_LO(46)` | `8.05 x 10^14` |
| LO-F budget at `k = 39` | `0.8279 delta` |
| Cheap-phase size at family constant (`k = 39`) | `2^4137.857` letters |
| Cheap-phase size at `C_LO(39)` | `8.58 x 10^12` letters |

The same values are unchanged by all post-v2 notes in this synthesis. See
§3.5.

## 3. Post-v2 note synthesis

The following table records the status-relevant post-v2 merged notes.
“Mechanical” means the note and its verifier pass; the verifier does not
prove the mathematics.

| Note | Type | Exact result | Labels/status | Audit state | Map impact |
| --- | --- | --- | --- | --- | --- |
| [two-block-certificates-506.md](two-block-certificates-506.md) | certificate/proposer | Theorem X2 (XREP-2); Lemmas C2, MONO2, INH, HD, RF, FR′; Proposition MB; witnesses `SAMECTX`, `SHADOW`, `SHADOW′`, `O2` in `H_X2` and outside `H_RM`; `BAL`, `TWO`, `HIGH-P` unchanged | [proved] for the repaired theorems; [numerical] for witness arithmetic; [judgement] for remaining obstructions | PASS with repairs R-TBC-1..R-TBC-5; review [two-block-certificates-506-review.md](two-block-certificates-506-review.md); audit [two-block-certificates-506-audit.md](two-block-certificates-506-audit.md) | `SAMECTX`, `SHADOW`, `O2` move from open to listed in the `2L <= h < K` row; `SHADOW′` is a new listed witness; `BAL`, `TWO`, `HIGH-P` stay open; family size unchanged. |
| [three-block-o3-506.md](three-block-o3-506.md) | certificate/obstruction note | O3-type obstruction by Proposition MB; explicit three-block pattern for the O3 witness; no affordable complete three-block family | [proved] for the obstruction criterion; [numerical] for the O3 witness; [judgement] for affordability | PASS with repairs R-3BO3-1..R-3BO3-3; review [three-block-o3-506-review.md](three-block-o3-506-review.md); audit [three-block-certificates-506-audit.md](three-block-certificates-506-audit.md) | Records O3 as an open witness; no open-set label change. |
| [three-block-certificates-506.md](three-block-certificates-506.md) | small research note | Lemma T3-CERT; fixed-span three-block test cost `O(L)` per read; explicit O3 pattern count 1 | [proved] for definitions/cost arithmetic; [finite-checked] for the O3 witness | not audited | not audited; not Lean-checked; no complete proposer. |
| [three-block-certificates-506-audit.md](three-block-certificates-506-audit.md) | audit | audits [three-block-o3-506.md](three-block-o3-506.md), not [three-block-certificates-506.md](three-block-certificates-506.md) | PASS with repairs R-3BCA-1..R-3BCA-2 | audit of the O3 note; the filename is misleading. |
| [twoblockcertsband-506.md](twoblockcertsband-506.md) | band/three-block synthesis | two-block certificates in the band; three-block O3 certificates | [proved]/[finite-checked] as stated | PASS with repairs R-TBC-1..R-TBC-3; audit [twoblockcertsband-506-audit.md](twoblockcertsband-506-audit.md) | Band obstruction records; no complete band mechanism. |
| [bl-twoblock-bandL-506.md](bl-twoblock-bandL-506.md) | band obstruction record | band forces end regime at truth scale; Witness B2 shows fixed end pattern fails; `EA_k` contains B2 certificates but is not complete | [proved]/[finite-checked] | independent audit [bl-twoblock-bandL-506-audit.md](bl-twoblock-bandL-506-audit.md) | Band row unchanged; B2 is a finite obstruction, not a map witness. |
| [bl-twoblock-bandL-eanext-506.md](bl-twoblock-bandL-eanext-506.md) | band extension check | BEA-OBS defeats obvious EA/SA/contiguous unions; explicit 3-block pattern for the BEA head | [finite-checked]/[imported] | independent audit [bl-twoblock-bandL-eanext-506-audit.md](bl-twoblock-bandL-eanext-506-audit.md) | No affordable complete band mechanism. |
| [bl-twoblock-band-eps1-20-506.md](bl-twoblock-band-eps1-20-506.md) | self-described audit note | residual decomposition `R_struct union R_meter` inside XREP-RM; meter obstructions | mixed | self-described only; audit-PASS claims for L=132/L=256/L=144/L=124/L=244/L=236/L=232 searches are not supported by cited source notes (L=132/L=256 absent; others exist but report no audit-PASS) and are recorded as unreliable in §6 | not used as authority for the contradicted claims. |
| [bl-balanced-twoblock-certificates-audit-506.md](bl-balanced-twoblock-certificates-audit-506.md) | audit/synthesis copy | re-records two-block certificate results, witnesses, band Witness B2/Corollary B3 | [proved]/[numerical] as stated | self-declared audited (R-TBC-1..R-TBC-5); verifier passes | no new map fact. |
| [bl-balanced-meters-bal-two-506.md](bl-balanced-meters-bal-two-506.md) | meter synthesis | BAL pair meter obstructed by `Bpair(AA) ~ 2.03 x 10^12` above budget; TWO weighted meter obstructed by missing `D_v != 0`/Nbad from `G_S`, lcm/balanced-invariant forms; HIGH-P verified facts | [proved]/[numerical] as stated | no independent audit | no new branch, no closure. |
| [bl-balanced-33-l144-search-506.md](bl-balanced-33-l144-search-506.md) | targeted search | no non-`SEP*` witness in searched range; 36 unique `(3,3)` pairs; max beta `0.046602999871599445 < 0.40` | [numerical] | not audited | negative evidence only; no nonexistence. |
| [bl-balanced-33-l148-search-506.md](bl-balanced-33-l148-search-506.md) | targeted search | no `(3,3)` hits in searched range | [numerical] | not audited | negative evidence only; no nonexistence. |
| [m2-band-census-506.md](m2-band-census-506.md) | finite census | 57 sampled primitive band candidates; 53 below `tau_W`; 1 unlisted by proxy | [numerical] | independent repair audit [m2-band-census-506-audit-repair.md](m2-band-census-506-audit-repair.md) | proxy miss corrected by [m2-band-census-unlisted-506.md](m2-band-census-unlisted-506.md). |
| [m2-band-census-unlisted-506.md](m2-band-census-unlisted-506.md) | candidate check | the unlisted candidate is a C_506 member and is listed by the real H_GEM criterion | [numerical]/[imported membership certificate] | independent audit [m2-band-census-unlisted-506-audit.md](m2-band-census-unlisted-506-audit.md) | no new outside-every-row band witness. |
| [bl-balanced-spread-nearconstant-audit-506.md](bl-balanced-spread-nearconstant-audit-506.md) | spread near-constant proposer | Theorems SNC-N/SNC-COP raw-complete only up to length caps; uniform `O(nL)` open | [proved] for capped statements; [judgement] for uniform gap | self-status says “audit under way”; not Lean-checked | conditional/unintegrated; no family count change. |
| [bl-balanced-spread-nearperiodic-audit-506.md](bl-balanced-spread-nearperiodic-audit-506.md) | spread near-periodic obstruction | per-lag `O(L)` statistic; direct all-lag route obstructed by `Theta(L^2)` work/read; no all-lag `O(L)` statistic | [proved]/[obstructed] as stated | not audited | no closure. |
| [packet-m2-opt-noisy-506.md](packet-m2-opt-noisy-506.md) | M2 packet / Lean formalization | Noisy5ChannelAlgebra (16 theorems) and Noisy5AdjacentLower (25 theorems); adjacent lower bound only; no 5% upper bound or algorithm | [formalized]/[numerical]/[judgement] | finite verifier and Lean kernel checks | M2 remains open. |

Additional post-v2 search packets (for example the many balanced `(2,3)`, `(2,4)`, `(3,3)` targeted searches and the `g0 = 2` near-twin Fourier/channel notes) are provenance only: they add search-space evidence and narrowing, but no open-set label change and no family-size/constant change.

## 4. Recomputed status of the open sets

### 4.1 `U(a)`

`U(a)` is the set of truths in `C_506(L)` that lie in no home class of the
current fast family `F_min`. The current synthesis keeps the map-v2
regime equalities and applies the post-v2 merged-evidence updates below.

| Regime | Status of `U(a)` | What remains / named members |
| --- | --- | --- |
| `L < 400` | empty | `SHORT` on `h < K4`; `G*` on `h >= K4`. |
| `R4` (`h >= K4`) | empty | `G*`. |
| `h = L`, `L >= 400` | nonempty | Proved member family `SPREAD2` / Proposition SPREAD. Other near-periodic/COP/odd-square families remain open in judgement. |
| `L < h < 2L`, `L >= 400` | open (no explicit member outside every row on record) | The sampled band candidate found by the census is a C_506 member and is listed by the real H_GEM criterion; it does not create a new outside-every-row member. |
| `2L <= h < K`, `L >= 400` | nonempty | `SHADOW`, `SAMECTX`, `O2`, and new `SHADOW′` move from open to listed by the audited XREP-2; `BAL`, `TWO`, `HIGH-P`, and `O3` remain open. |
| `R3` (`K <= h < K4`), `L >= 400` | open (no named open witness on record) | contained in `Res400` plus truths needing arbitrarily large `Q`. |

### 4.2 Named witness status after post-v2 evidence

| Witness | `h` | Current merged-evidence status | Exact source |
| --- | --- | --- | --- |
| `SPREAD2` | 262147 | open [proved] (Proposition SPREAD); a conditional SNC-N/SNC-COP listing below `L <= 2^4105` / `log2 L <= 2^4105` is recorded in the unaudited spread note | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.2; [bl-balanced-spread-nearconstant-audit-506.md](bl-balanced-spread-nearconstant-audit-506.md) |
| `SHADOW` | 6603 | listed by XREP-2 (audited); in the band, SHADOW-type windows remain open in the end regime | [two-block-certificates-506.md](two-block-certificates-506.md); [bl-twoblock-band-eps1-20-506.md](bl-twoblock-band-eps1-20-506.md) |
| `SAMECTX` | 7724 | listed by XREP-2 (audited) | [two-block-certificates-506.md](two-block-certificates-506.md) |
| `BAL` | 5000 | open (meter obstruction: `Bpair(AA) ~ 2.03 x 10^12` above budget) | [bl-balanced-meters-bal-two-506.md](bl-balanced-meters-bal-two-506.md) |
| `TWO` | 6000 | open (weighted-meter obstruction: missing `D_v != 0`/Nbad from `G_S`, lcm/balanced-invariant forms) | [bl-balanced-meters-bal-two-506.md](bl-balanced-meters-bal-two-506.md) |
| `O2` | 7000 | listed by XREP-2 (audited) | [two-block-certificates-506.md](two-block-certificates-506.md) |
| `HIGH-P` | 5100 | open in `F_min`; low threshold fails `(R1)`; high threshold is a member of the `+`-instance class | [bl-balanced-meters-bal-two-506.md](bl-balanced-meters-bal-two-506.md) |
| `SHADOW′` | 6603 | listed by XREP-2 (audited; new listed witness) | [two-block-certificates-506.md](two-block-certificates-506.md) |
| `O3` | 7000 | open (Proposition MB); three-block note gives an explicit finite-checked pattern for the O3 witness but no complete proposer | [two-block-certificates-506.md](two-block-certificates-506.md); [three-block-certificates-506.md](three-block-certificates-506.md) |

### 4.3 `U(b)(n, delta)`

- Cheap phase: every listed truth with
  `|S| <= (1 - 10^-6)(1 - 1/C) C/R(k)` is resolved by the cheap phase
  alone. At the family constant this is `|S| <= 2^4137.857` for `k = 39`;
  at `C_LO(39)` it is `|S| <= 8.58 x 10^12`.
- Residual: a listed truth is in `U(b)` only if `|S|` exceeds the
  cheap-phase threshold and one of the residual families holds. No member
  of either residual family is known beyond the settled sizes.
- Family I (`B = L` log-close rivals) and Family II (`B > L` near-twin
  rivals) remain obstruction-shaped, not excluded.

### 4.4 M2 completion test

Milestone 2 is complete only if both open sets are empty for every truth:
`U(a) = U(b)(n, delta) = ∅`. The current synthesis does not claim that.
Theorem M2-C remains conditional on
`S notin U(a) ∪ U(b)(n, delta)`.

## 5. Does the reduced family size or `C_LO(39)` change?

No.

- Fast family: `46`.
- Reduced family: `39`.
- `C_LO(39) = 6.825 x 10^14`; `C_LO(46) = 8.05 x 10^14`.
- Budget: `0.8279 delta`.
- The audited XREP-2 replaces two branches, so the family count is unchanged.
- The SNC-N/SNC-COP length-cap rows are recorded as conditional/unintegrated;
  they do not change the merged family count or `C_LO(39)`.

## 6. Epistemic separation

- **Imported:** statements imported from cited notes at their stated scope,
  especially the map-v2 rows, Theorem M2-C, XREP-2, band records, and meter
  algebra.
- **Proved:** new proofs in the post-v2 notes, for example XREP-2,
  Lemma B1, Lemma T3-CERT, the band regime laws, Lemma RES, and the O3
  obstruction criterion.
- **Numerical:** finite searches, censuses, witness parameters, and exact
  arithmetic on stated instances.
- **Conditional:** statements with explicit length caps or assumptions,
  for example SNC-N/SNC-COP below `L <= 2^4105` (direct) or
  `log2 L <= 2^4105` (FFT assumption), and the unintegrated SNC map rows.
- **Judgement:** interpretations, non-coverage remarks, “no explicit band
  member on record” judgments, and the ranking of next packets.

Explicitly not claimed:

- no closure of `U(a)` or `U(b)`;
- no milestone-2 completion;
- no general lower bound;
- no change to the goal or to other noise rates;
- no claim that any targeted search is exhaustive.

## 7. Conflicts and reconciliation

- [bl-twoblock-band-eps1-20-506.md](bl-twoblock-band-eps1-20-506.md)
  claims audit-PASS results for several balanced searches. The referenced
  L=132 and L=256 search notes do not exist in the repository. The referenced
  L=144, L=124, L=244, L=236, and L=232 search notes exist but report no
  audit-PASS result (they are targeted-search notes with no audit/PASS claim
  in their status or body). The verifier for
  [bl-twoblock-band-eps1-20-506.md](verify_bl_twoblock_band_eps1_20.py)
  does not check these audit claims. These claims are recorded here as
  unreliable and are not used as authority. (R-MAPV3-3)
- [bl-twoblock-bandL-506.md](bl-twoblock-bandL-506.md) and
  [bl-twoblock-bandL-eanext-506.md](bl-twoblock-bandL-eanext-506.md)
  self-status says “not independently audited”, but independent audit notes
  exist and pass. The audit records are treated as authoritative for the
  audited facts.
- [bl-balanced-spread-nearconstant-audit-506.md](bl-balanced-spread-nearconstant-audit-506.md)
  has inconsistent status text: a handover block says “NOT merged” and
  “audit under way”, while the file is merged and its body says “audit under
  way”. It is treated as an unaudited research note, not as an audited map row.
- [three-block-certificates-506-audit.md](three-block-certificates-506-audit.md)
  audits [three-block-o3-506.md](three-block-o3-506.md), not
  [three-block-certificates-506.md](three-block-certificates-506.md).
- [bl-balanced-listcompleteness-mapv2-audit-506.md](bl-balanced-listcompleteness-mapv2-audit-506.md)
  is a synthesis copy of the map-v2 repairs, not a new independent audit.

## 8. Verifier and evidence

The target verifier is
[verify_506_bl_balanced_mapv3_status.py](verify_506_bl_balanced_mapv3_status.py).
It is standard-library only and runs under `python3 -I`; `--mutate` is
supported. It checks:

- required note and verifier files exist;
- every relative link in the note resolves;
- key source files contain the quoted status phrases and identifiers;
- family-count and constant arithmetic (`46`, `39`, `6.825e14`,
  `8.05e14`, `0.8279`);
- named-witness status strings used in the tables;
- the contradicted L=132/L=256/L=144 claims are absent or explicitly marked
  unreliable;
- the three-block audit target is `three-block-o3-506.md`;
- the note contains the explicit no-closure and no-milestone-2-claim
  statements.

Run:

```bash
python3 -I docs/research/verify_506_bl_balanced_mapv3_status.py
python3 -I docs/research/verify_506_bl_balanced_mapv3_status.py --mutate
python3 scripts/check-research-docs.py
```

## 9. Ledger

**Question.** Give a precise, conservative post-v2 status synthesis for the #506 M2 open sets `U(a)` and `U(b)(n, delta)`, the named witnesses, the family size/constants, and the remaining work before the M2 completion test.

**Result.** The reduced family is still `k = 39` with `C_LO(39) = 6.825 x 10^14`; the fast family is still `k = 46` with `C_LO(46) = 8.05 x 10^14`; the LO-F budget is `0.8279 delta`. `U(a)` remains nonempty, and `U(b)(n, delta)` remains not excluded. Post-v2 audited evidence lists `SHADOW`, `SAMECTX`, `O2`, and the new `SHADOW′` via XREP-2; `BAL`, `TWO`, `HIGH-P`, and `O3` remain open. Targeted searches and censuses add finite evidence only; no targeted search is exhaustive. No note changes the reduced family size or `C_LO(39)`. Milestone 2 is not claimed closed; Theorem M2-C remains conditional on `S notin U(a) ∪ U(b)(n, delta)`.

**Epistemic class.** status-map synthesis of imported, proved, numerical, conditional, and judgement-labeled merged evidence; no new closure claim; not Lean-checked as a whole.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the merged map v2, its audits, and the cited post-v2 notes as sources of record. Conflicted self-descriptions are recorded as unreliable rather than adopted.

**Evidence.** [verify_506_bl_balanced_mapv3_status.py](verify_506_bl_balanced_mapv3_status.py) (default and `--mutate`); the cited source notes and verifiers.

**Failed approaches.** Treating the contradictory L=132/L=256/L=144 audit claims in [bl-twoblock-band-eps1-20-506.md](bl-twoblock-band-eps1-20-506.md) as authority; treating unaudited SNC rows as integrated map rows.

**Recommended next packet.** Resolve the remaining open items separately: the `BAL`/`TWO` meter obstructions, the open band and `R3` members, and the uniform all-lag work gap for spread near-periodic words; each must be proved or witnessed before any U(a)/U(b) label change.

**Branch and commit.** `research/506-s51-bl-balanced-mapv3-status-20261230`; target commit (this packet).
