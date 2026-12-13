# Independent audit of the guard-close reconciliation: the weak form of `(GUARD)` for `L < h < 2L` at `(C_G, C_0) = (3*10^7, 2^60)` (`2^65` general `delta`), the strong form open, `X10'` unchanged (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, not the author's note. Overall verdict: PASS with repairs (R-A to R-E below; no FAIL).** The audited note's load-bearing conclusions stand: the weak form of `(GUARD)` for `L < h < 2L` is proved for `Psi_W` at `(C_G, C_0) = (3*10^7, 2^60)` (integer-exponent form; `2^65` for general `delta`), conjoined with guard2's variance test at `C_G = 2^28` for all `h > L`; the strong form is open; `U_aud'''` and `C = 2^4149` are unchanged and `X10'` is not discharged. No exact counterexample to any load-bearing claim was found. The repairs are labelling/completeness repairs: one overstated `(P-complete)` sentence, the branch-constant labels, a missing two-factor union bound, and stale status/repair lines. No Lean, no milestone claim, no general lower bound. Exactly `eps = 1/20`; no other noise rate is considered.

Audited material: `docs/research/full-read-bl-guard-close-506.md` (282 lines) and `docs/research/verify_506_full_read_bl_guard_close.py` (221 lines) on `origin/research/506-s50-guardrec-20261212` at `34a2d8ef` (the note commit "weak (GUARD) for L<h<2L closes, strong form open"). That branch is **not merged into `origin/optimal-noisy`** at this audit's base, so those two files are cited by branch and commit in plain text rather than by local link. The shipped verifier was extracted at `34a2d8ef` and rerun (Section 6). This audit was written independently of the note's author and re-derives every load-bearing link.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps=1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A<=C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output).

Comparison material on this branch (accepted notes and their audits):
[full-read-length-guard-506.md](full-read-length-guard-506.md),
[full-read-bl-guard-506.md](full-read-bl-guard-506.md),
[full-read-bl-guard2-506.md](full-read-bl-guard2-506.md),
[full-read-bl-guard3-506.md](full-read-bl-guard3-506.md),
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md),
[full-read-bl-guard5-506.md](full-read-bl-guard5-506.md),
[full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) with
[full-read-bl-wholeread-audit-506.md](full-read-bl-wholeread-audit-506.md),
[full-read-bl-rw-506.md](full-read-bl-rw-506.md) with
[full-read-bl-rw-audit-506.md](full-read-bl-rw-audit-506.md),
[full-read-bl-rw-tiny-506.md](full-read-bl-rw-tiny-506.md),
[full-read-bl-rw-tiny3-506.md](full-read-bl-rw-tiny3-506.md),
[full-read-bl-rw-tiny4-506.md](full-read-bl-rw-tiny4-506.md),
[full-read-bl-wplus-506.md](full-read-bl-wplus-506.md),
[full-read-bl-stable-506.md](full-read-bl-stable-506.md),
[full-read-bl-e9word-506.md](full-read-bl-e9word-506.md) with
[full-read-bl-e9word-audit-506.md](full-read-bl-e9word-audit-506.md),
[full-read-bl-hierarchy-506.md](full-read-bl-hierarchy-506.md),
[full-read-bl-mi-506.md](full-read-bl-mi-506.md),
[full-read-bl-mi-truescale-506.md](full-read-bl-mi-truescale-506.md),
[full-read-bl-estar-506.md](full-read-bl-estar-506.md),
[composition3-promise-506.md](composition3-promise-506.md),
[x9-word-soundness-506.md](x9-word-soundness-506.md).

Companion verifier:
[`verify_506_full_read_bl_guard_close_audit.py`](verify_506_full_read_bl_guard_close_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision; about 16 s). Recorded output is in Section 7.

Labels: **PASS**, **PASS with repair**, **FAIL** are verdicts on the audited note's claims; **proved** means re-derived here or at an audited scope in a named note; **verified finite** means exact bounded computation, evidence for the listed instances only; **open** is unchanged from the source notes.

## 0. Verdict table

| # | Packet item | Verdict |
|---|---|---|
| 1 | Chain links against the exact statements and audited scopes; `R_W` split exact; classes (A)-(C) the complement | **PASS** |
| 2 | Weak versus strong form; what the composition needs where it is used | **PASS with repair** (R-A: the guard supplies a verifier, not a decoder; `c_10`, `C_{0,10}` are not established branch constants) |
| 3 | Every constant: `C_G`, `C_0`, `2^65`, `c_10`, `C_{0,10}`, `C_G = 2^28`, `11856`/`L >= 18`, `2^4150 > 2^4149` | **PASS with repair** (R-B: `C_{0,10} = 2^65` is conservative and conditional on the strong form; `2^60` is the integer-exponent value) |
| 4 | Completeness, runtime `O(nL)`, length-blindness, `B`-blindness | **PASS with repair** (R-C: the two-factor completeness union bound of the conjunction is not displayed; it holds) |
| 5 | Which status lines elsewhere must change; whether any existing statement is now wrong | **PASS with repair** (R-D: the list is directionally right but several entries are stale on `origin/optimal-noisy`; no mathematical statement is now false, only open/status labels are superseded) |
| 6 | Status labels and imports; finite checks evidence only; shipped verifier reproduction | **PASS with repair** (R-E: the e9word repairs are applied on `origin/optimal-noisy`, not "being applied"; shipped verifier output reproduced exactly) |

Overall: **PASS with repairs.** None of the repairs changes a theorem, a constant, a class, or an open/proved label of the audited note.

## 1. The chain, link by link (item 1) — PASS

The target is the weak soundness clause: fix `L >= 2`, `B >= L`, `u >= 3`, `S in C_506` with `|S| <= B`, `|S| > L`, and a length-`L` word `g`; assume `n >= C_0 N*(B,L,2^-u)`. The audited note's links are checked against the exact statements.

**L0-L4 (wholeread).** [full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) defines `Psi_W` (Section 2), proves deterministic worst-case `O(nL)` word-RAM including preprocessing and output (Section 3), completeness at `C_G = 3*10^7` (Section 4), Theorem R at `C_W = 2^60`, `kappa = 10^-9` (Section 6), and `(FEAT)` on classes (A) `p(S) != p(g)`, (B) some `|Delta_{s,a,b}| >= 1/h`, (C) `gamma_Let >= 1/(250 sqrt L)` (Section 7). The independent [wholeread audit](full-read-bl-wholeread-audit-506.md) is PASS with textual repairs R1-R4, and the current note has them applied (Section 7 is headed `L >= 18`; `R_W` carries `18 <= L`; the exclusive "LIN9 only" route wording is corrected to LIN9 **or** a sub-`1/h` boundary term; hierarchy/estar/guard5 provenance is updated). The audited note's L0-L4 restate these at exactly those scopes. No scope is stretched: Theorem R is used only with `L >= 18`, `S in C_506`, `L < h < 2L`, `B >= h`, `g` primitive, `n >= C_W N*`.

**L5 (`R_W => L > 11856`).** [full-read-bl-rw-506.md](full-read-bl-rw-506.md) Section 2: under order-1 equality `gamma_Let = lambda^2 W_block(S)`; guard4 Lemma 4.1 (`(I-W)`: primitive `S`, `L < h`, `W_block(S) >= 1/h`) gives `gamma_Let >= (196/225)(1/h) > 98/(225L)` (using `h < 2L`); `R_W` gives `gamma_Let < 1/(250 sqrt L)`; hence `L > (24500/225)^2`. Exactly:
```
225^2*11856 = 600210000 <= 600250000 = 24500^2 < 600260625 = 225^2*11857,
```
so `L >= 11857`, and `11856 >= 18`. The [rw audit](full-read-bl-rw-audit-506.md) is PASS with textual repairs R1a-R6c, applied. The `(I-W)` scope is the lemma's own (`L < h`, primitive `S`), not the `Psi_2` range. Correct.

**L6 (B50 on the non-tiny part).** rw Section 3, Lemma B50: for `L >= 18`, `L < h < 2L`, `u >= 3`, and `|Delta| >= 1/(50h)`, `Phi_BND,sab/T_B >= kappa M(S,g)`. Its constants re-derive: `Phi_BND >= gamma^2/35`, `T_B <= L`, `M <= 6125L/h^4`, so the ratio is at least `gamma^2 h^4/(214375 L^2) >= (gamma h)^2/214375 >= 1/535937500 > 10^-9`. The `L >= 18` hypothesis is supplied on `R_W` by L5. Correct.

**L7 (`R_W^{tiny}` empty).** [full-read-bl-e9word-506.md](full-read-bl-e9word-506.md) Theorem `EMPTY-TINY-E2` (Section 4.2) assumes exactly: `L < h < 2L`, `e = h1 - L1 >= 2`, `S` primitive, order-1 equality, `gamma_Let < 1/(250 sqrt L)`, and `max|Delta| < 1/(2h)`. Its Section 4.3 corollary extends the same proof to `e = 1`. Every hypothesis is implied by `R_W^{tiny}`: `S in C_506` gives primitivity; `R_W` gives order-1 equality and the letter bound; tininess `|Delta| < 1/(50h)` gives `max|Delta| < 1/(2h)` since `1/50 < 1/2`; and `e >= 1` always for `L < h < 2L` (`e = h1 - L1`, and `e < L1` forces `L1 >= 2`). So no scope is stretched. The [e9word audit](full-read-bl-e9word-audit-506.md) is PASS with repairs R-E1-R-E3 and no claim refuted; those repairs are applied on `origin/optimal-noisy` (R-E).

**L8 (Proposition D, `(FEAT)` in the Theorem R universe).** This is the audited note's own proposition. Take `L >= 18`, `u >= 3`, `S in C_506` with `L < h < 2L`, `g` primitive. If `(S,g) in R_W`, Proposition C applies (L5-L7: non-tiny by B50, tiny by emptiness). Otherwise, by the definition of `R_W` as the conjunction of `p(S)=p(g)`, `gamma_Let < 1/(250 sqrt L)` and all `|Delta| < 1/h` (with `S in C_506`, `g` primitive, `L < h < 2L` already in the universe), the complement is exactly the disjunction
```
p(S) != p(g)   or   gamma_Let >= 1/(250 sqrt L)   or   some |Delta_{s,a,b}| >= 1/h,
```
i.e. classes (A), (C), (B) respectively. The wholeread Section 7 proofs cover each. The partition is exact at every boundary (`=` goes to the complement on all three predicates, matching `R_W`'s strict `<`). The rw `R_W` (no `L` clause) and the wholeread `R_W` (`L >= 18`) agree in this universe. Correct.

**L9 (Proposition E, Theorem R transfer).** `(FEAT)` from L8, then wholeread Theorem R at `n >= 2^60 N*`, with `B >= h` supplied by `|S| <= B` in the weak clause and `D_B > 0` for primitive `g` by wholeread Section 5.1. Correct.

**L10-L12 (small `L`, `h >= 2L`, general `delta`).** `L <= 17`: guard3 Proposition 3.3 at `(10^6, 2^44)`; the guard3 re-audit is PASS with the non-primitive-`g` case repaired (`Psi_W` rejects non-primitive `g` outright, so the repair is not even needed here). `h >= 2L`: guard2 Proposition 3.2 at `C_G = C_0 = 2^28`, strong form, audited and re-audited after repairs N1-N3 -- **superseded 2026-12-13:** its variance inputs are refuted under the contiguous-window model ([full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) Section 8); the `h >= 2L` half is now supplied for `Psi_long` by that note (new, independently audited) at `(2^29, 2^200)`/`2^205`, so with Theorem SG-2L the strong `(GUARD)` holds for all `h > L` at exactly `eps = 1/20` (contiguous circular uniform-start read model, `B >= |S|` in soundness). General `delta`: guard3 Corollary 3.4c's exponent shift `N*(B,L,2^-u) <= 25 N*(B,L,delta)` for `u = ceil(log2(1/delta)) + 2`; guard3 states it conditional on `X2'(c)`, which is **PROVED** in [composition3-promise-506.md](composition3-promise-506.md) Section `X2'` (status line "PROVED"; `X2'(c)` is item (c) there). Direction check: the shift is an upper bound on the cost of reducing the error, so `n >= 2^65 N*(delta)` implies `n >= 2^65/25 N*(2^-u) = (32/25) 2^60 N*(2^-u) >= 2^60 N*(2^-u)`; the audited note uses it in this direction.

**L13 (composition budget).** `125 max(C_0, c_10) = 125*2^65 < 2^4148` and `2^4148 + 1 <= 2^4149`; `2^4149` unchanged. Correct (R-B only labels `C_{0,10}`).

**Notes not load-bearing.** The guard5, truescale, hierarchy, MI and estar notes are not imported by the chain. wplus and stable are cited only inside e9word's context (wplus `COLLAPSE` context; stable as unaudited context, not imported). I found no hidden dependence on them.

## 2. Weak versus strong (item 2) — PASS with repair

The weak form fixes `g`: `Pr[Psi_W accepts g] <= 2^-u` for each candidate. The strong form is `Pr[exists length-L g : Psi_W accepts g] <= 2^-u`. In the composition, `(P-sound)` for a branch is the event that the branch **outputs** a verified `(g,C)` with `g` not a rotation of `S`; since the branch's output `g` is a function of the data, bounding it needs either the strong form or a separate bound on the branch's candidate set. The audited note says exactly this ("a branch that selects its candidate from the data needs the strong form, or a separate bound on its candidate set"), and it correctly concludes that the weak form does **not** discharge `X10'`. The [guard note](full-read-bl-guard-506.md) Section 4.2 agrees: "a guard that only checks one given `g` (the weak form) is a candidate verifier; the strong form is a length decision."

The strong form is correctly labelled **OPEN**, with a proof-technique obstruction, not an impossibility: per-candidate exponents are `Theta(u)` with an `L`-independent coefficient, the candidate set is `4^L`, and the union costs `2L`; the note records that no counterexample and no lower bound are proved. That matches [guard3](full-read-bl-guard3-506.md) Section 6.4 ("proof-technique gap, not an impossibility") and the guard2 Theorem A context (pairwise separation exists).

**Repair R-A (overstated `(P-complete)` and branch constants).** Section 4 says "It certifies `(P-complete)` on `H_10 = {S : |S| = L}`". A verifier alone does not certify `(P-complete)`: the branch must also **produce** a rotation of `S` from the reads (a decoder). What the guard supplies is the verifier half of `(P-complete)` at `c_10 = 3*10^15`; the existing `X10'` subclasses supply decoders only on their classes, and no decoder for all of `H_10` is known. Likewise `c_10` and `C_{0,10}` are not established branch constants: `c_10 = 3*10^15` is the verifier-side completeness constant, and `C_{0,10} = 2^65` would be a `(P-sound)` constant only if the strong form held (it is open). The note's own conclusion already says `X10'` is not discharged, but these two sentences should carry the same qualifier.

## 3. Constants (item 3) — PASS with repair

| Constant | Value used | Source / exact check | Verdict |
|---|---|---|---|
| `C_G` (weak guard, `L<h<2L`) | `3*10^7` | wholeread completeness; dominates the small-`L` `10^6` | exact, PASS |
| `C_0` (integer-exponent form) | `2^60` | wholeread Theorem R `C_W` | exact, PASS |
| `C_0` (general `delta`) | `2^65` | `25*2^60 <= 2^65` (`32/25` slack) | exact, PASS |
| `c_10` | `3*10^15` | `C_G/10^-8`; `N*(L,L,2^-u) >= 10^-8 L(u+ln L)` | exact as the verifier-side constant, R-A |
| `C_{0,10}` | `2^65` | general-`delta` soundness | exact but conditional on the strong form; `2^60` is the integer-exponent value, R-B |
| `C_G` (all `h > L`) | `2^28` | `max(3*10^7, 2^28)` | exact, PASS |
| `R_W` range | `L >= 11857 > 11856 >= 18` | exact window above | exact, PASS |
| union bookkeeping | `4^2074 = 2^4148 < 2^4149 < 2^4150 = 4^2075` | exact powers | exact, PASS |

The `2074` comparison is a correct necessary-condition style statement: `4^L <= 2^4149` fails for `L >= 2075`, so the composition constant cannot absorb the candidate union there. It is not a claim that the union-bound strategy first fails at `L = 2075`, and it should not be read as one: the per-candidate exponent coefficient is `A = 2^60*10^-9*ln2/6 > 10^8`, independent of `L`, so the union bound at `C_W = 2^60` (per-candidate failure `<= 2e^{-Au}`) would in fact close for `L` up to `(A-1)u/(2 ln 2)`, of order `10^8 u`, and it fails only for all sufficiently large `L` because `A` is fixed. The correct reading of the `2074` line is "the final constant `2^4149` cannot absorb a factor `4^L`", not "the union bound fails at `L = 2075`". The note's conclusion (strong form open, no impossibility) is unaffected. My verifier [H] records exactly this: `4^2074 = 2^4148 < 2^4149 < 2^4150 = 4^2075` and `A > 10^8`.

**Repair R-B.** In Section 0 and the ledger, write `C_{0,10} = 2^65` as "the general-`delta` verifier constant, conditional on the strong form for `(P-sound)`; in the integer-exponent form `2^60` suffices". The value is not wrong (it is conservative), but it should not read as an established branch constant.

## 4. Completeness, runtime, blindness (item 4) — PASS with repair

The audited note's statements match the wholeread audited ones: `Psi_W` is deterministic, worst-case `O(nL)` word-RAM for `n >= 1` including the `O(L^2)` all-lag preprocessing and `O(L^{3/2})` primitivity check (absorbed above the gate `n >= 10^7 L`), output one bit; it uses neither `h` nor `B`. Completeness at `C_G = 3*10^7` is the wholeread theorem (gate conversion `u + ceil(log2 L) + 3 <= 3(u + ln L)`; components at `2^{-(u+1)}` and `2^{-(u+2)}`).

**Repair R-C (conjunction completeness).** Corollary F+ conjoins `Psi_W` with guard2's variance test and claims the completeness clause at `C_G = 2^28`. Each factor fails with probability at most `2^-u`, so the conjunction needs the union bound: wholeread failure is at most `(3/4)2^-u`, guard2 at most `16 e^{-14u}`, and `16 e^{-14u} <= (1/4)2^-u` for `u >= 3` (using `e >= 27/10`; exact check in verifier [F]). Hence the total is at most `2^-u`. The inequality is true, but the one-line union bound should be displayed. No constant changes.

## 5. Status lines elsewhere (item 5) — PASS with repair

No existing **mathematical** statement becomes false. What changes are open/status labels. The audited note lists 15 items; the list is directionally right, but several entries are stale relative to `origin/optimal-noisy`:

- `R_W^{tiny}` emptiness is **not** in the rw status line. [full-read-bl-rw-506.md](full-read-bl-rw-506.md) still says sub-cases (ii)/(iii) "remain open" and `(GUARD)` OPEN. Its Section 6 verdicts and Section 9 limitations are likewise superseded. The audited note's parenthetical "already in the status line (e9word)" is only true of the e9word status line.
- The e9word status line **already** says `R_W^{tiny}` is empty for all `e,d` in (i)/(ii)/(iii) and repairs R-E1-R-E3 are applied. [full-read-bl-rw-tiny-506.md](full-read-bl-rw-tiny-506.md), [full-read-bl-rw-tiny3-506.md](full-read-bl-rw-tiny3-506.md), [full-read-bl-rw-tiny4-506.md](full-read-bl-rw-tiny4-506.md) and [full-read-bl-stable-506.md](full-read-bl-stable-506.md) already carry update lines recording COLLAPSE / e9word emptiness.
- [full-read-bl-wplus-506.md](full-read-bl-wplus-506.md) Section 6 and its status still call sub-cases (ii)/(iii) open; [full-read-bl-guard5-506.md](full-read-bl-guard5-506.md) is missing from the audited note's list even though its status says `(GUARD)` OPEN outside the Theorem S3 classes, which the weak form now supersedes.
- The wholeread Section 8 verdict ([full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md)), the guard note Section 4.5 ([full-read-bl-guard-506.md](full-read-bl-guard-506.md)), the guard4 Section 8 range statement ([full-read-bl-guard4-506.md](full-read-bl-guard4-506.md)), and the length-guard Section 6.1 ([full-read-length-guard-506.md](full-read-length-guard-506.md)) all still say the weak form is open; they need "weak form PROVED by Theorem GC; strong form OPEN".
- [full-read-bl-stable-506.md](full-read-bl-stable-506.md) Section 7 still says "whether any word pair realizes the matrix shadow is open"; the e9word note (now audited) answers it negatively by word symmetry `C_X(r*)=C_X(r)^T`, so that open label is superseded even though the note's status update mentions only sub-cases (ii)/(iii).
- [composition3-promise-506.md](composition3-promise-506.md) and [x9-word-soundness-506.md](x9-word-soundness-506.md) need no change: `X10'` stays open, `U_aud'''` and `C = 2^4149` are unchanged, and no tag is upgraded. Correct.

**Repair R-D.** Refresh the list against the current tree: mark rw, wholeread, guard, guard4, guard5 and length-guard as needing the weak-form update; mark e9word, stable, rw-tiny, tiny3, tiny4 (and tiny2 where relevant) as already updated; and drop the claim that rw's status line already records `R_W^{tiny}` emptiness.

## 6. Labels, imports, finite evidence, shipped verifier (item 6) — PASS with repair

**Labels.** The note's status line says "research reconciliation note, not independently audited" and distinguishes "proved here", "imported audited", "conditional", "open", "verified finite". The main theorem is labelled proved from audited imports, the strong form OPEN, the finite verifier evidence. That is honest and matches this audit's assessment.

**Imports.** The Section 8 ledger lists each import at its scope: wholeread `Psi_W`/`Phi`/`(FEAT)`/`R_W` and Theorem R; rw `R_W`/`R_W^{tiny}`/Lemma Q/B50/`D>0`; `(I-W)` guard4 Lemma 4.1; `(I-E9int)` (not used in the closure); `(I-ln2)`; `(I6)`; `(I7)`; guard2 `h>=2L`; e9word `EMPTY-TINY-E2` plus the `e=1` corollary; the `(GUARD)` statement. Each is at an audited scope. One stale import line:

**Repair R-E.** The note says the e9word repairs "are being applied in the e9fix packet" (Section 2.1 L7) and "are not yet applied to the e9word note in this tree" (Section 8, Limitations), and repeats it in Section 6 item 10. On `origin/optimal-noisy` they **are** applied (the e9word status line says "those repairs are applied here"). Replace with "applied on `origin/optimal-noisy` (e9fix); they are textual/coverage repairs and do not change `EMPTY-TINY-E2`". This does not affect the closure.

**Finite checks are evidence only.** Section 7 of the audited note says the computations are evidence for the finite instances and exact constant identities; the all-parameter statements are the propositions. Correct.

**Shipped verifier reproduction.** Rerun at `34a2d8ef` with `python3 verify_506_full_read_bl_guard_close.py`: the output is byte-for-byte the note's recorded Section 7 output (26 `[ok]` lines, the `NUMERIC-INT pairs checked=34720 R_W=24 tiny=24 primitive-tiny=0` line, and `OK: all guard-close checks passed`; 19 s here). Independently, my verifier re-checks the same constants and the finite identities (Section 7 below), including a 612-case orbit grid and `(KEY)` on real word pairs.

## 7. Finite verifier (this audit)

[`verify_506_full_read_bl_guard_close_audit.py`](verify_506_full_read_bl_guard_close_audit.py) (standard library and `fractions.Fraction` only; exact arithmetic; no randomness). It shares no code with the shipped verifier and checks:

- **[A]** the constant arithmetic: `3*10^7 >= 10^6`, `2^60 >= 2^44`, `25*2^60 <= 2^65` with slack `32/25`, `max(3*10^7,2^28)=2^28`, `max(2^65,2^28)=2^65`, `125*2^65 < 2^4148`, `125*3*10^15 < 2^4148`, `2^4148+1 <= 2^4149`, `10^8*3*10^7 = 3*10^15`, `2^65*10^-8 >= 2*3*10^7`, `1/(50h) < 1/(2h)`, `98/225 > 1/250` in exact squared form, the `B50` denominator `35*6125 = 214375` and the threshold ratio `1/535937500 > 10^-9`, `8750*(7/10)=6125`, and the gate-conversion residual `2u+lnL-4 > 0`.
- **[B]** the exact `R_W` window `225^2*11856 <= 24500^2 < 225^2*11857`, `11856 >= 18`, and `(196/225)/h > 98/(225L)` for `h < 2L` on `L < 300` (with the exact step `196L > 98h`).
- **[C]** exhaustive binary pairs at `L = 2..5`, `h = L+1..2L-1` (34720 pairs): `in R_W` iff not (order-1 differs or some gap `>= 1/h` or letter-large); exact tiny/non-tiny partition; every tiny `R_W` pair has `S_{i+L}=S_i`, period `d`, non-primitive `S`; no primitive-`S` tiny `R_W` pair.
- **[D]** the e9word orbit identity on a 612-case grid `d <= 6`, `e <= 6`, `L1 <= 30`, `gcd(L1,h1)=1`, including 174 `beta=0` (`e=1`) cases, 39 empty-low-group cases and 813 fixed points: `r <-> r*` is an involution, `W_r = S_{r*}`, `sum_O W = (dL1/2) sum_O n`, and the orbit-constant consequence for two test sequences.
- **[E]** the e9word `(KEY)` identity on real word pairs at the PER threshold `max|Delta| < 1/(2h)` for `(L,h)` in `(4,5),(4,6),(4,7),(6,8),(6,9),(6,10),(8,10)` (528 `PER` pairs): `M_{r*}=M_r^T`, `K_a = dL1 Emat(a,a)` with integer `Emat(a,a)`, the grouped equations `(G')`, and `Emat` integrality.
- **[F]** the two-factor completeness union bound: `2*(10/27)^14 < 1` (the slack improves with `u`, using `e >= 27/10`), `16*(10/27)^42 <= (1/4)*2^-3`, and `(3/4)2^-u + (1/4)2^-u = 2^-u`.
- **[G]** the integer threshold `floor((L1-1)/50)+1 = ceil(L1/50)` and `50|m| < L1 iff |m| < L1/50` for `L1 <= 500`.
- **[H]** `4^L = 2^(2L)`, `4^2074 = 2^4148 < 2^4149 < 2^4150 = 4^2075`, and the `L`-independent per-candidate coefficient `2^60*10^-9*ln2/6 > 10^8`.
- **[I]** the B50 boundary value `(1/50)^2/(35*6125) = 1/535937500 > 10^-9`, and `sqrt(11856) < 24500/225 < sqrt(11857)` in exact squared form.

Recorded output 2026-12-12: all `[ok]`, ending
```
[ok] [E] word pairs at the PER threshold: SYM, K_a=dL1 Emat(a,a), grouped (G'), Emat integrality
[ok] [F] (3/4)2^-u + (1/4)2^-u = 2^-u, so the conjunction completeness holds
[ok] [H] 4^2074 = 2^4148 < 2^4149 < 2^4150 = 4^2075
OK: all guard-close audit checks passed
```
with the numeric lines `pairs checked=34720 R_W=24 tiny=24 primitive-tiny=0`, `grid cases=612 beta0=174 empty-low=39 fixed-point r=813`, and 528 `PER` word pairs across the seven `(L,h)` instances. These computations are evidence for the listed finite instances only; the all-parameter content is the proofs in the audited source notes.

## 8. Repairs (exact)

- **R-A (Section 4 and the ledger, item 2).** Replace "It certifies `(P-complete)` on `H_10 = {S : |S| = L}`" by "It supplies the completeness-verifier half on `H_10 = {S : |S| = L}` at `c_10 = 3*10^15`, given a decoder that outputs a rotation of `S`; the existing `X10'` subclasses supply decoders only on their classes." Label `c_10` as the verifier-side constant and `C_{0,10}` as conditional on the strong form.
- **R-B (Section 0, Theorem GC constants, ledger, item 3).** Write `C_{0,10} = 2^65` as "general-`delta` verifier constant, conditional on the strong form; `2^60` in the integer-exponent form". No value changes.
- **R-C (Corollary F+, proof, item 4).** Add: "Completeness of the conjunction: wholeread failure `<= (3/4)2^-u`, guard2 failure `<= 16e^{-14u} <= (1/4)2^-u` for `u >= 3` (`e >= 27/10`), total `<= 2^-u`."
- **R-D (Section 6 list, item 5).** Refresh: rw, wholeread, guard, guard4, guard5 and length-guard need the weak-form update; e9word, stable, rw-tiny, tiny3, tiny4 (and tiny2 where relevant) already carry it; rw's status line does not record `R_W^{tiny}` emptiness.
- **R-E (Section 2.1 L7, Section 8 Limitations, Section 6 item 10, item 6).** Replace "repairs being applied in the e9fix packet / are not yet applied in this tree" by "applied on `origin/optimal-noisy` (e9fix); textual/coverage repairs only, `EMPTY-TINY-E2` unchanged".

## 9. Limitations

- This audit re-derives the chain and the exact constants, and independently checks finite instances of the algebraic identities; it does not re-audit guard2, guard3, guard4, wholeread, rw or e9word themselves. They are accepted at their audited scopes as labelled (wholeread audit PASS with R1-R4 applied; rw audit PASS with R1a-R6c applied; e9word audit PASS with R-E1-R-E3 applied; guard2/guard3/guard4 audits/re-audits PASS at the used items).
- The `(I-W)` import, `(I-ln2)` bracket, `(I6)`, `(I7)`/`X2'(c)` and Theorem R's `(I1)-(I5)` are used exactly at their stated scopes; no new axiom is introduced.
- The strong form is not proved here, no counterexample to it is constructed, and `X10'` is not discharged. No Lean, no milestone completion, no general lower bound.
- Finite checks cover only the listed instances; the word-pair `(KEY)` checks have small `L1`, so they cannot exhibit tiny-nonzero gaps (which need `L1 > 50`). That regime is covered by the e9word proof (as audited) and by the parameter-level orbit grid, not by word enumeration.

## 10. Failed approaches (recorded)

- *Breaking the `11856` window or the constants.* No counterexample: the exact squares sandwich the transition and every displayed ratio re-derives.
- *Breaking `(KEY)` on word pairs.* No failure at the seven finite instances; the orbit identity holds on all 612 grid cases, including `beta=0`, empty low group and fixed points.
- *Constructing a primitive-`S` tiny `R_W` pair.* None found in the exhaustive small instances; consistent with `EMPTY-TINY-E2` (and with the wplus `COLLAPSE` and stable analyses for the all-zero part). This is evidence only, as the all-parameter statement is the audited proof.
- *Treating the weak form as sufficient for `X10'`.* It is not: the branch's output is data-dependent, so the per-candidate bound does not control the existential event. This is the audited note's own conclusion, and this audit agrees.

## Ledger

- **Question.** Careful independent audit of the note that assembles the whole-read length guard for `L < h < 2L` (#506 milestone 2, exactly `eps = 1/20`): each chain link against the exact statements and audited scopes; the exact `R_W` tiny/non-tiny split at `1/(50h)`; classes (A)-(C) as the complement; weak versus strong form and what the composition needs where it is used; every constant (`C_G`, `C_0`, `2^65`, `c_10`, `C_{0,10}`, `C_G = 2^28`, `11856`/`L >= 18`, `2^4150 > 2^4149`); completeness, `O(nL)` runtime, length- and `B`-blindness; the status lines that must change; status labels, imports, finite-evidence labelling and shipped-verifier reproduction. Base `origin/optimal-noisy` at `91a84687`.
- **Result.** **PASS with repairs; no FAIL.** Every link matches its source at an audited scope: wholeread `Psi_W`/Theorem R/classes (A)-(C); rw `R_W => L >= 11857` and B50 at `1/(50h)`; e9word `EMPTY-TINY-E2` plus the `e=1` corollary (hypotheses contained in `R_W^{tiny}`, `1/50 < 1/2`); exact complement and exact split; Theorem R transfer with `B >= h`; guard3 Proposition 3.3 and Corollary 3.4c (with `X2'` PROVED in composition3); guard2 Proposition 3.2 at `2^28`. Constants all exact: `C_G=3*10^7`, `C_0=2^60`, `2^65` (`25*2^60` plus `32/25` slack), `c_10=3*10^15`, `C_{0,10}=2^65` (conservative, conditional on the strong form; `2^60` integer form), `C_G=2^28` for the conjunction, `L >= 11857 > 11856 >= 18`, `4^2074=2^4148 < 2^4149 < 2^4150=4^2075`. The weak form is correctly the fixed-candidate form; it is not sufficient for `(P-sound)` of a data-dependent branch, and the strong form is correctly OPEN (proof-technique gap only, no counterexample, no lower bound). Repairs: R-A (`(P-complete)` sentence and branch-constant labels), R-B (`C_{0,10}` label), R-C (conjunction completeness union bound), R-D (status-line list refresh), R-E (e9word repairs already applied). Shipped verifier output reproduced exactly.
- **Epistemic class.** Independent audit: re-derivations of the chain at audited scopes, exact constant arithmetic, and an independent exact verifier (finite checks are evidence for listed instances only, as labelled). No Lean, no milestone claim, no general lower bound.
- **Assumptions.** #506 scope lock (exactly `eps=1/20`; `C_506`; `h >= L >= 2`; common read length `L`; neither `h` nor `B` to the estimator); imports at audited scopes as listed in Section 1 and Section 6; `(I-W)`, `(I-ln2)`, `(I6)`, `(I7)`/`X2'(c)`, guard2 Proposition 3.2, e9word `EMPTY-TINY-E2` and the `e=1` corollary, wholeread Theorem R.
- **Evidence.** Sections 1-6 re-derivations; `verify_506_full_read_bl_guard_close_audit.py` recorded in Section 7 ([A] constants, [B] `11856` window, [C] exhaustive small pairs, [D] 612-case orbit grid, [E] 528 `PER` word pairs for `(KEY)`, [F] conjunction union bound, [G] `m`-space threshold, [H] `2L` bookkeeping, [I] B50 boundary); shipped verifier `verify_506_full_read_bl_guard_close.py` at `34a2d8ef` rerun with byte-identical output.
- **Failed approaches.** Breaking the `11856` window or constants (none); breaking `(KEY)` on word pairs (none at seven instances); constructing a primitive tiny `R_W` pair (none in the exhaustive small instances, consistent with the emptiness proof); treating the weak form as sufficient for `X10'` (it is not, and the note says so).
- **Recommended next packet.** (i) Apply the R-A-R-E repairs and the Section 5 status-line refresh when the guardrec branch is integrated. (ii) Strong form for `L < h < 2L`: candidate-uniformity (chaining/covering over the `4^L` candidates or a composite lower bound) or a certified obstruction; this is the only item between the weak form and `X10'`. (iii) If the strong form lands, re-check the tag 7/8/11 upgrades at `C_0 = 5 max(C_0^{slice}, C_0^g)` and the `X10'` `(P-complete)` obligation on `H_10`.
- **Branch and commit.** Branch `research/506-s50-gcaudit-20261212`, based on `origin/optimal-noisy` at `91a84687`; verifier commit `c45e6d32`; note commit recorded in the push (see `git log` on the branch). Not merged; no GitHub post.
