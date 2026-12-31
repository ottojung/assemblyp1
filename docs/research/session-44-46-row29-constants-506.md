# Explicit constants for map rows 44-46 and row 29 (HANDOVER priority 5, #506 M2)

Status: research note (proof-hygiene constant record), not audited, not
Lean-checked. 2026-12-31. No M2 closure claim. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (exactly
`epsilon = 1/20`, M2 only).

Purpose: record/derive the explicit constants for the HANDOVER priority 5 rows
named "session-44/45/46 rows and row 29" — interpreted as list-completeness map
v2 rows 44 (`XREP-RMs`), 45 (`XREP-RMm`), 46 (`FMARK`), and 29 (monotone lap)
— in one checkable place. This is a hygiene consolidation; it does not change
any theorem, label, or map status.

Sources (already on `optimal-noisy`):
- rows 44-45: [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)
  Theorem RM / Proposition SC-RM / Lemma LM (audited PASS R-MD-1..R-MD-5);
  extracted in [const-rows-44-46-506.md](const-rows-44-46-506.md).
- row 46: [full-length-marker-proposer-506.md](full-length-marker-proposer-506.md)
  Theorem FM / Proposition RB (audited PASS R-FM-1..R-FM-7); extracted in
  [const-rows-44-46-506.md](const-rows-44-46-506.md).
- row 29: [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
  (E11, audited PASS) and [monotone-lap-cq-506.md](monotone-lap-cq-506.md)
  (R-MLC-1 explicit `C_Q`).

## Rows 44-45: `XREP-RMs` / `XREP-RMm` (map v2 rows 44-45)

Source: medium-and-dominant-runs-506.md (Theorem RM). Parameters:
`L >= 400`, `h > L`, state M.

- Read constant: `c_RM = 6 x 10^10` (map `c_q`).
- Exact `Need` maximum on the exact range `H < 12800`: `5.775005 x 10^10` at
  `(L,j,k) = (404, 1, 30)` (`h_min = 405`, `k = k_S = 30`) [numerical, source
  verifier D].
- Ratio to `XREP-R` at same point: `5.775005e10 / 5.33806e10 = 1.0818546...`.
- Majorant region `H >= 12800`, `42 <= k <= 400`:
  `G(k) := Phi(k, max(12800, (5/4)^k))`, maximum `G(42) = 1.468 x 10^10`
  [numerical, source verifier D].
- Tail `k > 400`: non-constant terms sum below `2 x 10^-7` at `k=400`
  (two-block `4.4 x 10^-8`, `XREP-R` part `6.2 x 10^-8`, rest below `10^-31`),
  so majorant is below meter constant `+ 2 x 10^-7` for every `k > 400`
  [proved by source term-expansion argument; numerical at k=400].
- Meter contribution to `Need` constant:
  `<= (2/3) * 52500 * 16 * 4 * 36 * rho * 0.6932 * 14 = 8.25268464 x 10^8`
  with `rho = 3307/3136`.
- Per-block failure: `<= 2^-9 + 2*2^-12 = 10 * 2^-12 = 0.00244140625`.
- Amplification: for `g >= u/2`, `u>=3`,
  `2^g (10 * 2^-12)^(g/2) = (40/4096)^(g/2) <= 2^(-1.66*u) <= 2^-u`.
- Time: worst-case `O(nL + L)` word-RAM (source Theorem RM).

Derived/recorded explicit constant: `c_RM = 6 x 10^10` is an explicit absolute
read constant (covers exact max + tail margin). No optimality claimed.

## Row 46: `FMARK` (map v2 row 46)

Source: full-length-marker-proposer-506.md (Theorem FM). Parameters:
`L >= 400`, `h = L`, state M.

- Read constant: `c_FM = 1.25 x 10^12` (map `c_q`).
- Exact `Need(L)` maximum on `400 <= L <= 2 x 10^5`:
  `1.2070 x 10^12` at `L = 414`, where
  `Need(L) := (2/3) * 10^8 * max(N_blk/L, W_blk/L^2)` [numerical, source
  verifier E].
- Majorant for `L >= 2 x 10^5`: `M(2 x 10^5) = 7.42 x 10^10`; every majorant
  term is `a (ln L)^j (ln ln L)^i L^(-q)` with `a>=0, i<=1, j<=6, q>=0.77`,
  decreasing once `q ln L > j+1` (holds for `L>=2 x 10^5`) [proved form +
  numerical evaluation].
- Per-block failure: `<= 2^-12 + 2^-12 + 2^-11 = 2^-10`.
- Amplification: for `g >= u/2`, `u>=3`,
  `2^g * 2^(-5g) <= 2^(-2u) <= 2^-u`.
- Time: worst-case `O(nL + L)`, at most `3 nL` work (R-FM-5 literal constant).
- Family-count effect: adds one branch; `R(46)=71.7996 + 6 log2(46/16)=
  80.941... <= 89.8` (proved arithmetic).

Derived/recorded explicit constant: `c_FM = 1.25 x 10^12` is an explicit
absolute read constant (covers exact max + majorant tail). No optimality
claimed.

## Row 29: monotone lap (map v2 row 29)

Source: monotone-lap-certificate-506.md (audited E11) + monotone-lap-cq-506.md
(proved bound R-MLC-1). Row 29 is the monotone rounded-spectra / lap
certification branch (`(D)+(A)-(E)`, `R3`, `L >= 400`, map constant shown as
`absolute`).

The source theorem states "for a sufficiently large fixed integer `C=C_Q`...".
R-V2-5 flagged this read constant as unquantified/judgement-like. The explicit
sufficient constant (R-MLC-1) is:

`K_Q := 8*Q^2*16^Q + 2`,
`C_Q(Q) := 160000 * K_Q = 160000 * (8*Q^2*16^Q + 2)`.

This is sufficient for every fixed `Q>=1` and every branch (A),(B),(C),(E) of
the monotone-lap note, for `n >= C_Q(Q) * h^4 * t / L` (with the note's
hypotheses). Derivation summary (see monotone-lap-cq-506.md §3): Bernstein
guard needs `C >= 122880`; short-pattern Chebyshev needs `C >= 458752*K_Q/3`;
large-gap guard needs `C >= 28672/3`; basic guards need only small `C`.
`160000*K_Q >= 458752*K_Q/3` closes the binding case.

Representative values:
- `Q=1`: `K_1 = 130`, `C_Q(1) = 20,800,000` (covers (A),(B),(E)).
- `Q=2`: `K_2 = 8,194`, `C_Q(2) = 1,311,040,000`.
- `Q=4`: `K_4 = 8,388,610`, `C_Q(4) = 1,342,177,600,000` (covers Q<=4).
- `Q=6`: `K_6 = 4,831,838,210`, `C_Q(6) = 773,094,113,600,000`.

Explicit-constant status: row 29 now has an explicit sufficient formula
`C_Q(Q)`. The constant is exponential in `Q` (proof-hygiene, not practical);
this matches the role of other absolute constants in the note. The remaining
judgement in the monotone-lap note is mathematical (subclass hypotheses / open
full regime), not read-constant quantification. The map-v2 table still displays
`absolute` and does not print this formula; that display update is a separate
proof-hygiene map-edit, not made here.

## Exact gap (what this note does NOT close)

- Rows 44-46: no constant gap; this note only consolidates already-audited
  explicit constants.
- Row 29: the read constant is explicit as `C_Q(Q)` (sufficient). The gap that
  remains is only presentational (map-v2 text still says "absolute" rather than
  showing the formula) and mathematical scope (monotone-lap subclass hypotheses
  remain). No M2 closure claim.
- K_M / Lemma M is a separate HANDOVER priority 5 item ("a quantified K_M") and
  is not claimed here except by citation to existing notes.

## Verification

```sh
python3 -I docs/research/verify_506_session_44_46_row29_constants.py
python3 -I docs/research/verify_506_session_44_46_row29_constants.py --mutate
python3 scripts/check-research-docs.py
```
