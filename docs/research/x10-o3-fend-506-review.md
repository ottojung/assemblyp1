# Independent audit: x10-o3-fend-506 (O3 short-end remainder boundary, d=q)

Status: **independent audit note** (2026-12-23). This review audits
`docs/research/x10-o3-fend-506.md` and
`docs/research/verify_506_x10_o3_fend.py` on branch
`research/506-s50-o3fend-20261223` at `cb776394ba970759c4ae376a5d76d68a70bc9250`
(note commit; audit carried on `research/506-s50-o3fendaudit-20261223`).
Scope lock: #506 milestone 2, exactly `epsilon = 1/20`, unknown length
`h >= L >= 2`, common read length `L`, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)`. O3/E16 remain OPEN.

I did not write the target. I read the target note/verifier, the scope lock
(`joint-input-linear-goal-506.md`), the O3/E16 gap-map entry, the cited
audited notes/reviews (`x10-o3-forceshort-506.md` + review R-O3FS-1..6,
`x10-o3-force-506.md` + review R-O3F-1..4, `x10-o3-claim-506.md` + review
R-O3CL-1..2), and spot-checked the imported repaired forms named by the note.
Only repaired/audited forms were used.

## Commands run

- `python3 docs/research/verify_506_x10_o3_fend.py` -> `OK x10-o3-fend default` with
  `A:{'cases':330,'idcut':330,'period':6930}`, `B:{'cases':572,'coords':30602}`,
  `C:{'good':14157,'bad':1925,'sharp':55}`, `D:{'counts':572,'max_last':14}`,
  `E:{'checks':1716,'violations':0}`, `F:{'ok':1}`.
- `python3 docs/research/verify_506_x10_o3_fend.py --mutate` -> `OK x10-o3-fend mutate 10/10`.
- `python3 docs/research/verify_506_x10_o3_fend_audit.py` -> `OK x10-o3-fend-audit default`
  (independent engine cross-checks 248 for q<=4 definitional-vs-bitmask; S0 q<=12 572 cases
  all <=q+t-1 with maxima/argmax pinned; ID-CUT 572/30602; PERIOD good=14157 bad_s<t=1925 sharp=55;
  SHORT-CLOSE arithmetic 1716; pinned instances 3).
- `python3 docs/research/verify_506_x10_o3_fend_audit.py --q13-only` -> `OK x10-o3-fend-audit q13-only`
  (q=13: 156 cases, max=21, argmax=(9,11), violations=0). This independently recomputes the note's
  q=13 manual S0 claim.
- `python3 docs/research/verify_506_x10_o3_fend_audit.py --mutate` -> `OK x10-o3-fend-audit mutate 10/10`.
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK m2-gap-map (104 checks)`.
- `python3 scripts/check-research-docs.py` -> `OK (research docs)`.

## Verdicts

| # | Item | Verdict | Notes |
|---|---|---:|---|
| 1 | Verdict table items 1-8 justified; row 5 is logical consequence of imported FINITE-SYSTEM/SHORT-CLOSE only | **PASS with repair R-O3FD-1** | Rows 1-4,6-8 are justified by the note's argument/imports at the stated scopes. Row 5 overclaimed "closed by SHORT-CLOSE iff S0(q,rho,t) <= q+t-1": SHORT-CLOSE is sufficient (S0 bound => closure) but not stated/proved as necessary. The equivalence is instead (under PERIOD) "S0 bound iff finite/full limit system has no primitive common zero" (FINTE-SYSTEM). Narrowed in note (R-O3FD-1). |
| 2 | PERIOD (s >= t, t < q): no proof claimed; computed ranges correct; no unrestricted periodicity reintroduced (R-O3FS-5) | **PASS** | No proof claimed. Ranges match: q<=12 this verifier, q<=14 forceshort deep. Sharpness at s=t-1 is in the verifier (55 sharp (q,t) pairs). The statement is restricted to s>=t; unrestricted periodicity is not reintroduced (R-O3FS-5). |
| 3 | ID-CUT stays OPEN/CONJECTURE (R-O3SB-6) except rho=0 imported audited; computed ranges correctly scoped | **PASS** | Row 2 states OPEN/CONJECTURE (R-O3SB-6) and rho=0 PROVED (imported audited). q<=12 this verifier / q<=22 forceshort deep are correctly scoped. |
| 4 | Direct bound S0(q,rho,t) <= q+t-1: no proof for all q; q<=12 computed; q=13 manual claim independently recomputed or narrowed explicitly | **PASS** | No all-q proof claimed. q<=12 is computed by the packet verifier and independently by the audit verifier (572 cases, all <=q+t-1). q=13 was described as "manual exact scan, this session"; the audit verifier independently recomputed it (`--q13-only`, 156 cases, max 21 at (9,11), no violation). Note narrowed to make this explicit (R-O3FD-1). |
| 5 | d=q short-end remainder closure claim correctly scoped (depends on imported SHORT-CLOSE side conditions and on S0 bound evidence as stated) | **PASS** | "Verified for q<=11 by forceshort audit..." matches forceshort deep (q<=11) and audit. "For q<=13 by this session's S0 table + Corollary SHORT-CLOSE" is supported by q<=12 default verifier + q=13 independent recomputation, and by SHORT-CLOSE arithmetic side conditions (Block E, 1716 checks) under the audited SHORT-CLOSE import. The claim is scoped as COMPUTED exact on audited imports, not a general-q proof. |
| 6 | Scope/hygiene: exactly epsilon=1/20; O3/E16 stays OPEN; no leaf upgraded; c=3 NOT STARTED; LIMIT-FORCE(1) not used; LIMIT-Z kept as conjecture; no set-equality/fixed-instance-span claim; no new axiom/sorry/admit | **PASS** | Scope line present. O3/E16 OPEN/UNCHANGED. c=3 NOT STARTED. LIMIT-FORCE(1) recorded false (not used). LIMIT-Z kept as CONJECTURE (not used as theorem). REFL bijection only; no set equality / fixed-instance-span claim. Docs+Python only; no Lean/axiom/sorry/admit. |
| 7 | Verifier: pinned/non-vacuous checks and semantic mutations confirmed; independent audit verifier provided | **PASS** | Packet verifier rerun: default OK with pinned counts; mutate 10/10. Counts are pinned in code; failures fatal via `check`/`main`. No floating point/randomness. Block D checks actual S0 values against maxima/argmax and bound; C checks PERIOD equalities/failures; B checks ID-CUT basis coordinates; E checks arithmetic side conditions. Independent audit verifier `verify_506_x10_o3_fend_audit.py` (stdlib only, no code reuse, separate implementation with definitional cross-check for q<=4) confirms q<=12 S0/ID-CUT/PERIOD/arith and q=13 S0 (q13-only). Mutations 10/10. |
| 8 | Gap-map: add AUDIT-STATUS only if appropriate without upgrading label (O3 must remain OPEN) | **PASS** | Added an AUDIT-STATUS line to E16 recording this audit (R-O3FD-1) without changing E16's label (OPEN) or O3 status. |

## Repairs made

- **R-O3FD-1 (2026-12-23, note boundary wording):** narrowed row 5 and Sec 2.2 boundary lemma in `x10-o3-fend-506.md`. The note had "closed by SHORT-CLOSE iff `S0(q,rho,t) <= q+t-1`"; repaired to "S0 bound is sufficient for SHORT-CLOSE to close..." and the equivalence is stated only under PERIOD as "S0 bound iff finite/full limit system has no primitive common zero" (FINITE-SYSTEM). Also made the q=13 manual S0 claim explicit as independently recomputed by the audit verifier. No closure claim added; O3/E16 remain OPEN.

## Residual risk / not claimed

- No proof for all q of PERIOD, ID-CUT, or S0(q,rho,t) <= q+t-1.
- q=13 is computed (audit verifier), not a general argument; q>=14 remains unverified by computation here.
- SHORT-CLOSE/E-FORCE/ROT-CLS closure remains conditional on the audited imports and on the S0 bound evidence as stated.
- O3/E16 remain OPEN. No leaf upgraded. Milestone 2 is not complete.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3FD-1 (boundary-lemma sufficiency wording + q=13 recomputation made explicit); O3/E16 remain OPEN.**
