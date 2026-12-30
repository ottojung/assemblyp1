# Audit: O3 `c = 2`, `q ∤ m` E-FORCE short-end remainder boundary at `d = q` (x10-o3-fend-506)

Status: **independent audit note; no closure claim.** Issue #506 milestone 2,
exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Branch `research/506-s51-o3fend-audit-20261230`, based on
`origin/optimal-noisy`.

Audited target:
[x10-o3-fend-506.md](x10-o3-fend-506.md) ("O3 `c = 2`, `q ∤ m`: E-FORCE
short-end remainder boundary at `d = q` (exact `S0` to `q <= 12`, `q = 13`
manual, no general proof)", status research note with exact finite checks;
contains audit repair note R-O3FD-1 dated 2026-12-23). Original verifier:
[verify_506_x10_o3_fend.py](verify_506_x10_o3_fend.py). Audit verifier
(independent): [verify_506_x10_o3_fend_audit.py](verify_506_x10_o3_fend_audit.py).

Cited audited sources/imports read against their audited scope:
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) +
[review](x10-o3-forceshort-506-review.md) (R-O3FS-1..6, PASS with repairs),
[x10-o3-force-506.md](x10-o3-force-506.md) +
[review](x10-o3-force-506-review.md) (R-O3F-1..4, PASS with repairs),
[x10-o3-claim-506.md](x10-o3-claim-506.md) +
[review](x10-o3-claim-506-review.md) (R-O3CL-1..2),
[x10-o3-idcut-506.md](x10-o3-idcut-506.md) +
[review](x10-o3-idcut-506-review.md) (R-O3IC-1..3, ID-CUT CONJECTURE;
ID-CUT-0 PROVED imported; LIMIT-Z CONJECTURE not proved),
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) +
[review](x10-o3-s0bound-506-review.md) (R-O3SB-1..6, D-Q-COND conditional on
ID-CUT; REMAINDER-UNREACHABLE PROVED; S0-FREE/S0-BOUND PROVED),
[x10-o3-revz-506.md](x10-o3-revz-506.md) +
[review](x10-o3-revz-506-review.md) (R-O3RZ-1..2; REFL bijection only, no set
equality; LIMIT-FORCE(1) FALSE),
[x10-o3-limitz-506.md](x10-o3-limitz-506.md) +
[review](x10-o3-limitz-506-review.md) (R-O3LZ-1..4; TAIL-CUT PROVED,
LIMIT-CONTAIN PROVED, LIMIT-Z CONJECTURE),
[x10-o3-mind-506.md](x10-o3-mind-506.md) +
[review](x10-o3-mind-506-review.md) (R-O3M-1..3),
[x10-o3-span-506.md](x10-o3-span-506.md) +
[review](x10-o3-span-506-review.md) (R-O3S-1..5; fixed-instance span not
proved near G),
[x10-o3-ring-506.md](x10-o3-ring-506.md) +
[review](x10-o3-ring-506-review.md) (R-O3R-1..6),
[x10-o3-eid-506.md](x10-o3-eid-506.md) +
[review](x10-o3-eid-506-review.md) (R-O3E-1..3),
and chain context from `x10-o3-base*`/`x10-o3-rotcls*` notes and reviews as
named by the audited packet. Repairs cited by the packet are treated as in
force: R-O3FS-1..6, R-O3F-1..4, R-O3CL-1..2, R-O3SB-1..6, R-O3IC-1..3,
R-O3RZ-1..2, R-O3LZ-1..4, R-O3M-1..3, R-O3S-1..5, R-O3R-1..6, R-O3E-1..3,
R-O3DF-1, R-O3L-1..6, R-O3SH-1..3 and the base/ROT-CLS repair families.

## 0. Verdict

| # | Check | Verdict |
|---|---|---|
| 1 | Note reads cited audited forms at audited scope (no removed claim reintroduced) | **PASS** |
| 2 | Verdict table items 1-8 labels match cited theorems/evidence at stated scope | **PASS** (with R-O3FD-1 already applied in-note) |
| 3 | Boundary lemma for `d=q`, `G-k in [1,q-1]`, `q ∤ k` is mathematically correct | **PASS** (after R-O3FD-1 narrowing; see §2) |
| 4 | Original verifier `verify_506_x10_o3_fend.py` is correct for stated claims | **PASS** |
| 5 | Audit verifier `verify_506_x10_o3_fend_audit.py` is independent, correct, and covers mutations | **PASS** |
| 6 | No closure / no out-of-scope claim | **PASS** |

**Overall verdict: PASS.** No new mathematical closure. R-O3FD-1 (already in
the note) is the only repair; it is a scope/wording narrowing, not a weakened
theorem or changed finite count.

## 1. Verdict-table audit (items 1-8)

1. **Lemma PERIOD for all `q` (`s >= t`, `t < q`) — OPEN; COMPUTED exact in
   scanned ranges (`q <= 12` this verifier, `q <= 14` forceshort deep; sharp at
   `s = t-1`).** Correct. Forceshort states PERIOD as COMPUTED exact (not
   proved), checked `q <= 12` / deep `q <= 14`, with sharpness at `s=t-1`
   (R-O3FS-5 records the old unrestricted refutation and confirms PERIOD is the
   restricted `s>=t,t<q` statement). The note does not claim a proof. Label
   matches.

2. **ID-CUT for all `q` (`L_{q+rho} = -cut_t`) — OPEN / CONJECTURE (R-O3SB-6);
   `rho = 0` PROVED (imported audited); COMPUTED exact in scanned ranges
   (`q <= 12` this verifier, `q <= 22` forceshort deep).** Correct. S0bound/idcut
   mark ID-CUT as CONJECTURE (R-O3SB-6/R-O3IC-2), with `rho=0` PROVED
   (ID-CUT-0/E-RHO0/E-FORCE-0 imported audited). Forceshort Block B gives
   `q <= 20` / deep `q <= 22` basis-complete checks (R-O3FS-1 notes basis
   completeness). Label matches.

3. **Direct bound `S0(q,rho,t) <= q+t-1` for all `q` — OPEN (no proof);
   COMPUTED exact for `q <= 12` (this verifier) and `q = 13` (manual exact
   scan, this session; independently recomputed by the audit verifier,
   R-O3FD-1); no violation found.** Correct. Forceshort gives exact S0 for
   `q <= 10` / deep `q <= 11`; this note extends to `q <= 12` and manual
   `q = 13`. The audit verifier recomputes `q = 13` exactly (`--q13-only`:
   156 cases, max 21 at (9,11), no violation). "No proof for all q" is
   explicit. Label matches.

4. **`d = q` short-end remainder `G-k in [1,q-1]`, `q ∤ k`, `rho != 0` — OPEN
   for general `q`; verified (COMPUTED exact, on audited imports) for `q <= 11`
   by forceshort audit and for `q <= 13` by this session's S0 table +
   Corollary SHORT-CLOSE.** Correct with scope as written. Forceshort audit
   (R-O3FS-2/4/6) confirms the `d=q` remainder is verified for `q <= 10` /
   deep `q <= 11` by exact S0 + SHORT-CLOSE. This note's S0 table gives
   `S0 <= q+t-1` for `q <= 12,13`; SHORT-CLOSE is an audited/imported proved
   corollary (forceshort Sec. 4.3, review PASS) whose arithmetic side
   conditions hold for admissible `d=q` instances (`G >= 5q+1`, `L >= 5q+1`,
   `t` non-orbit). The note correctly qualifies "on audited imports" and
   "COMPUTED exact". It does not claim a proof for general q. Label matches.

5. **Boundary lemma (which instances remain) — PROVED HERE as a logical
   boundary ...** Correct after R-O3FD-1. See §2.

6. **`E-FORCE` for `rho != 0` in general / `ROT-CLS-(1)` for `h >= 2d` — OPEN
   (no counterexample).** Correct; matches force/forceshort/revz/claim/rotcls
   chain status.

7. **`c = 3` — NOT STARTED.** Correct.

8. **O3 / E16 — OPEN / UNCHANGED; no leaf upgraded; milestone 2 not complete.**
   Correct; consistent with scope lock and gap-map discipline.

## 2. Boundary lemma check (main audit target)

Target statement (note §2.2 + R-O3FD-1): for the `d = q` short-end remainder
(`G-k in [1,q-1]`, `q ∤ k`, `rho != 0`), the exact remaining mathematical
input is (1) PERIOD for all `q`, (2) `S0(q,rho,t) <= q+t-1` for all relevant
`q,rho,t`, (3) ID-CUT for all `q`; with SHORT-CLOSE sufficient from (2) and
PERIOD making (2) equivalent to "no primitive common zero of the finite/full
limit system".

Check:
- **Remainder parametrization.** `t := G-k in [1,q-1]` and `q ∤ k` is exactly
  the `d=q` short-end remainder in repaired form (R-O3S0-1/R-O3SB-1 context:
  `k=G-q` is an orbit since `q | (G-k)`, hence excluded; remainder is
  `G-k in [1,q-1], q ∤ k`). Also `q ∤ t` follows from `q ∤ k` and `G ≡ rho
  (mod q)`? No: `t = G-k`, so `q ∤ t` is equivalent to `G not≡ k (mod q)`.
  But the note states `q ∤ k` as the non-orbit condition on k and `t in
  [1,q-1]` gives `q ∤ t` automatically. The non-orbit condition for the
  t-parameter in SHORT-CLOSE is `q ∤ t` and `q ∤ (G-t)=q ∤ k`; both are
  satisfied. The note's hypothesis includes `q ∤ k` and `t in [1,q-1]`; this
  is sufficient. (No repair needed.)
- **Side conditions for SHORT-CLOSE.** Forceshort review R-O3FS-4 requires
  `L <= G`, `t` non-orbit, and admissibility arithmetic. The note states
  `S0 <= L-q-1` and `G >= S0+q+t` are arithmetic under `G >= 5q+1`,
  `L >= 5q+1` (from admissibility `5m<6L`, `L<=G`, `d=q`). This matches the
  forceshort proof: `S0 <= q+t-1 <= 2q-2 <= 4q <= L-q-1` and
  `G >= 5q+1 >= S0+q+t`. The note does not restate `L<=G` explicitly in §2.2
  but §1 includes `L <= G` in the regime and the scope is the normal form
  where `L<=G` is assumed. Acceptable.
- **Sufficiency vs equivalence (R-O3FD-1).** Correct. `S0 <= q+t-1` means no
  primitive common zero of `L_1,...,L_{q+t-1}` by definition of S0; this is
  exactly the finite-system condition. Under PERIOD, finite system = full
  limit system, so the equivalence holds. SHORT-CLOSE uses the S0 bound as a
  sufficient condition to get E-FORCE/ROT-CLS-(1) via LIMIT-REDUCTION + REFL +
  EFORCE-ROTCLS; it does not require PERIOD. The converse (E-FORCE => S0
  bound) is not claimed and would be false as stated without PERIOD. R-O3FD-1
  correctly narrowed this.
- **Role of ID-CUT.** Correctly described as a separate identity giving the
  `q+rho` hit / conjectured (R-O3SB-6), not required by SHORT-CLOSE. This
  matches s0bound/forceshort: ID-CUT would imply LIMIT-FORCE(q,rho,t,q+rho)
  but converse is not proved (R-O3IC-2), and SHORT-CLOSE uses S0 directly.
- **E-FORCE / ROT-CLS-(1) reduction.** Correctly routed through
  LIMIT-REDUCTION (audited, d-free form used at audited scope; R-O3F-2 notes
  d-independence of L_s is computed not proved, but forceshort/L-IND/M-IND are
  the imported basis — the note imports LIMIT-REDUCTION as audited), REFL
  bijection only (R-O3SH-2/R-O3RZ-2), EFORCE-ROTCLS (R-O3R-3). The note does
  not claim set equality `Z_L(k)=Z_L(G-k)` and does not use LIMIT-FORCE(1).
- **Does it "correctly reduce E-FORCE/ROT-CLS-(1) at that instance"?** Yes,
  as a sufficient closure criterion for the named remainder instances: if
  S0(q,rho,t) <= q+t-1 is proved for the relevant family, then SHORT-CLOSE
  gives E-FORCE and ROT-CLS-(1) at those instances (under the stated
  admissibility side conditions). The note does not claim this is necessary,
  and does not claim it closes O3.

Conclusion: the boundary lemma is mathematically correct in its repaired form.

## 3. Verifier audit

### Original verifier (`verify_506_x10_o3_fend.py`)

- Independent implementation (not shared with forceshort verifier, as stated).
- Exact integer bitmask pair counts on the 2m circle; no randomness; no
  floats.
- Definitional coverage: builds `S=w+v+z`, `T=w+w` from the normal form,
  computes `D_s` and `L_s = D_{s+q}-D_s`; computes `cut_t` directly.
- Checks A-F reproduce/pin the claimed counts: A (330 S0 cases, digest,
  330 ID-CUT, 6930 PERIOD equalities for q<=10), B (572/30602 q<=12), C
  (14157 good, 1925 bad, 55 sharp q<=12), D (572 S0 values q<=12, max/argmax
  pinned through q=13 table entries present), E (1716 arithmetic side
  conditions), F (pinned instances including S0(13,1,6)=1, S0(8,4,21)=4,
  S0(8,5,21)=20).
- `--mutate` gives 10 semantic mutations, all caught. Mutations cover sign,
  sharpness, off-by-one, primitive-filter omission, wrong period, wrong lag,
  boundary tightness, pinned instance, side-condition boundary, argmax pin.
- Claim/implementation match: the note's claimed default counts match the
  verifier pins. q=13 manual extension is not in default run but is stated as
  manual; the audit verifier recomputes it.
- No arithmetic/claim mismatch found.

### Audit verifier (`verify_506_x10_o3_fend_audit.py`)

- Independent (explicitly no shared code). Uses a separately written bitmask
  engine and also a naive definitional pair-count cross-check for q<=4
  (248 comparisons) before the main checks.
- Confirms the same finite claims: S0 q<=12 (572 cases, digest/argmax/max
  pinned), ID-CUT q<=12 (572 cases, 30602 coords, basis), PERIOD q<=12
  (14157 good, 1925 bad s<t, 55 sharp), SHORT-CLOSE arithmetic q<=12
  (1716), pinned instances (3), q=13 full recomputation available via
  `--q13-only`/`--q13`/`--deep`.
- `--mutate` passes (10/10). Mutation coverage is comparable to original and
  catches sign/threshold/off-by-one/primitive-filter/period/lag/tightness/
  instance/arithmetic/argmax errors.
- Minor note: default mode reports q=13 as pinned-instance-only unless
  `--q13`/`--q13-only`/`--deep` is passed; this is honest and matches its own
  output. The full q=13 claim is independently checked by `--q13-only`
  (PASS, 156 cases, max 21, argmax (9,11), 0 violations).

No verifier defect found.

## 4. Scope / hygiene

- Exactly `eps = 1/20` only; no other noise rates. PASS.
- No Lean, no `axiom`/`sorry`/`admit`. PASS.
- No closure claim for O3/E16/milestone 2. PASS.
- `c = 3` remains NOT STARTED. PASS.
- Imported claims are used at audited scope; removed/false claims
  (LIMIT-FORCE(1) false, LIMIT-Z conjecture, unrestricted periodicity refuted,
  set-equality not claimed, fixed-instance span not claimed) are not
  reintroduced. PASS.
- The audited note was not modified by this audit.

## 5. Repairs

- **R-O3FD-1 (already present in audited note, 2026-12-23):** narrowed row 5 /
  boundary lemma from an over-strong "iff closure" phrasing to the correct
  "SHORT-CLOSE sufficient; PERIOD gives finite/full-system equivalence; S0
  bound iff no primitive common zero of finite/full limit system under
  PERIOD". Confirmed correct. No new repair required.

## 6. Evidence

Commands run (2026-12-30, this worktree):

- `python3 -I docs/research/verify_506_x10_o3_fend.py` -> `OK x10-o3-fend default` (blocks A-F printed).
- `python3 -I docs/research/verify_506_x10_o3_fend.py --mutate` -> `OK x10-o3-fend mutate 10/10`.
- `python3 -I docs/research/verify_506_x10_o3_fend_audit.py` -> `OK x10-o3-fend-audit default` (S0 572, ID-CUT 572/30602, PERIOD 14157/1925/55, arithmetic 1716, pinned 3, q13 pinned-instance-only).
- `python3 -I docs/research/verify_506_x10_o3_fend_audit.py --mutate` -> `OK x10-o3-fend-audit mutate 10/10`.
- `python3 -I docs/research/verify_506_x10_o3_fend_audit.py --q13-only` -> `OK x10-o3-fend-audit q13-only` (engine cross-checks 248, q=13 total=156 max=21 argmax=(9,11) violations=0).
- `python3 scripts/check-research-docs.py` -> `OK`.

## 7. Epistemic class

- **PROVED (inherited/imported, audited scope):** BASIS-2 application and the
  imported FINITE-SYSTEM / SHORT-CLOSE logical boundary as stated; REFL
  bijection / EFORCE-ROTCLS / LIMIT-REDUCTION used only at audited scope.
- **COMPUTED exact (finite):** q<=12 default and q=13 q13-only checks listed
  above; original verifier default+mutate.
- **CONJECTURE / OPEN:** PERIOD for all q; ID-CUT for all q (rho=0 proved);
  S0(q,rho,t) <= q+t-1 for all q; E-FORCE for rho!=0 in general;
  ROT-CLS-(1) for h>=2d; O3/E16.
- **NOT STARTED:** c=3.

No closure claim.

## 8. Failed approaches / non-results

- No general proof of PERIOD, ID-CUT, or S0 <= q+t-1 found/audited.
- No counterexample found in scanned ranges.
- LIMIT-FORCE(1) remains false (R-O3RZ-1); unrestricted periodicity remains
  refuted (R-O3FS-5 context); LIMIT-Z remains conjecture (R-O3LZ-2/R-O3IC-1).

## 9. Recommended next packet

Only a packet that directly closes one named boundary input under the scope
lock: (i) a symbolic/uniform proof of PERIOD for all q, or (ii) a direct
proof of `S0(q,rho,t) <= q+t-1` for all relevant q,rho,t (which would close
the d=q short-end remainder via SHORT-CLOSE), or (iii) a symbolic proof of
ID-CUT for all q (insufficient alone without (ii)/(i)+(ii)). Any such packet
must keep O3/E16 open unless it actually proves the full needed implication
chain.

## 10. Ledger

- **Question:** Independently audit `x10-o3-fend-506.md` (O3 c=2, q ∤ m,
  d=q short-end remainder boundary) at exactly `eps=1/20`, M2 scope lock.
- **Result:** PASS. Verdict-table labels match audited cited scope; boundary
  lemma is correct in its R-O3FD-1-narrowed form; no new repair needed;
  original and independent audit verifiers pass (default + mutate; q13-only).
- **Epistemic class:** COMPUTED exact finite checks + PROVED imported boundary
  logic; no general-q proof; O3/E16 OPEN.
- **Evidence:** commands in §6; audit verifier `verify_506_x10_o3_fend_audit.py`;
  original verifier `verify_506_x10_o3_fend.py`.
- **Failed approaches:** no general symbolic closure; no counterexample in
  scanned range.
- **Next packet:** symbolic PERIOD or direct S0 bound for all q (see §9).

Ledger:
- audit verdict: PASS (R-O3FD-1 already applied in note; no new repairs)
- audited note: `docs/research/x10-o3-fend-506.md` (unchanged)
- original verifier: `docs/research/verify_506_x10_o3_fend.py` (PASS default, PASS --mutate)
- audit verifier: `docs/research/verify_506_x10_o3_fend_audit.py` (PASS default, PASS --mutate, PASS --q13-only)
- scope: #506 M2, exactly `eps=1/20`, no closure claim
