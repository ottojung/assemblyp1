# The weight clause `(I)` on the `O2` slice: exact reduction, a uniform obstruction band, and the reference-scale obstruction (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **research note, partial result; exact obstruction, no branch.**
Session 50, 2026-12-22, branch `research/506-s50-o2weightI-20261222`, based on
`origin/optimal-noisy` at `a9b5ae67`. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion.
**The weight clause `(I)` is not proved; `(SUP')` on `R2_open`, `(P-complete)`
and `(P-sound)` on `R2_open`, `(PSOUND)`, `X8'`, `O2`, `E13` and milestone 2
remain open; no leaf is upgraded.** This note is **unaudited**; its labels are
its own.

This note is the `O2` packet on the weight clause `(I)` of
[r2-sup3-506.md](r2-sup3-506.md) Theorem 7.2 (the accuracy hypothesis under
which Lemma 6.5 returns the exact multiplicities and `h`). It builds on the
repaired forms of [r2-sup3-506.md](r2-sup3-506.md) (`R1-R14` in force), and on
[x10-o2-support-506.md](x10-o2-support-506.md) (`R-O2SU-1..7` in force,
Theorem 6.1 imported audited). It does not reopen any recorded failed
approach.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output).

Companion exact verifier:
[`verify_506_x10_o2_weightI.py`](verify_506_x10_o2_weightI.py) (standard
library only; exact `int`/`Fraction` arithmetic; logarithms as rational
brackets from the `atanh` series after a power-of-two reduction, with a
geometric remainder; no floating point in any decision; no randomness; every
block fatal; a mutation block that requires real checks to fail on
semantically changed inputs). It checks the finite arithmetic of this note;
it checks no analytical proof.

## 0. Verdicts, in packet order

| # | Item | Verdict |
|---|---|---|
| 1 | The weight clause `(I)`: state it exactly, prove it, or give the exact obstruction at the tightest instance | **STATED EXACTLY; NOT PROVED; TWO EXACT OBSTRUCTIONS PROVED.** `(I)` is the conjunction of `(I_pair)` and `(I_tri)` of [r2-sup3-506.md](r2-sup3-506.md) Sec. 9.1; the triple inequality implies the pair one (Lemma 2.1, **proved here**). The extremal parameters are `m = 60 L Kguard`, `M_G = h`, `Bcap_eff = h` (Lemma 2.2, **proved here**), which define the explicit ratio `R(L,h)` (Definition 2.3). **Cap band:** for every `400 <= L <= 575` and every `h in R2`, `(I)` fails for every admissible `m`, `M_G`, `Bcap_eff`; the exact minimum of the band is at `(L,h) = (551,662)`, `R in (1.2567,1.2568)` (Theorem 3.1, **proved here** with rational logarithm brackets; **computed exact** pin). **Reference scale:** for every `L >= 400`, at `h = ceil(6L/5)`, `B = h`, `u = 3` and `n = 30000 B^4 u/L`, the actual `m` satisfies `m <= C_m h^3/L` with `C_m < 13680`, so the mass term alone exceeds the threshold, `t_C^2/Delta^2 >= (1/5700) L^2 ln(4800L) > 406` at `L = 400` and increasing (Theorem 4.3, **proved here**); at `L = 400` the exact `m` is `1891060164` and the exact ratio is `R in (185.14,185.15)` (**computed exact**). |
| 2 | If proved: what it gives for the `O2` leaf | Conditional answer, since `(I)` is not proved: at a parameter where `(I)` holds, Theorem 7.2 gives the exact `(A_S, m)`, hence `h` and exact weights `m/h` (the `(SUP')` weight clause with error `0`), on `R2_pair^m`/`R2_tri^m` in `O(nL)`, still conditional on the guard, `(DET)`, `(MAR)` and the support recovery of Lemma 5.2. It would not by itself upgrade `O2`/`E13`: the support half on `R2_open` and the uniform `(DET)`/`(MAR)` remain open. The delivered obstructions give nothing positive for the leaf; they rule out the audited rounding route on the stated regions. R-O2WI-3 (audit, 2026-12-22): the conditional consequence is stated exactly instead of `Not applicable`. |
| 3 | What is proved and what remains for `O2` | **`O2` stays OPEN.** Proved here: `(I) <=> (I_tri)`, the extremal reduction, the cap-band failure on `[400,575] x R2` with the exact minimizer, the boundary point `R(576,692) < 0.9308`, and the reference-scale failure for every `L >= 400` at `B = h`. Imported audited: the `(I)` statement and the `R2` envelope. Computed exact (evidence for the listed instances): the logarithm brackets, the pins `Kguard(400) = 26214800`, `cap(400) = 629155200000`, `m_ref(400,480) = 1891060164`. Open: a proof of `(I)` at any parameter, the exact set where `(I)` holds, the weight clause for a different estimator, `(SUP')` on `R2_open`, the branch `X8'`, `O2`, `E13`, milestone 2. `(I)` is **not** uniformly false: the audited table of [r2-sup3-506.md](r2-sup3-506.md) Sec. 9.2 records holding rows at `L = 4000`, `B in {10^15, 10^18}` (**imported audited**). |

Labels: **proved here** is a mathematical argument in this note; **imported
audited** a statement of a merged note with its recorded audit status;
**computed exact** a finite exact computation, evidence for the listed
instances only; **computed float** is not used for any decision; **open** no
proof.

## 1. Setting and imports

### 1.1 Benchmark and envelope (imported audited)

`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`;
`C_506 = C_506(L)` is the class of primitive circular DNA words `S` with
`h = |S| >= L >= 2` and singleton own-length `L`-spectrum fibre; reads are
`n` iid oriented uniform-start length-`L` windows with every coordinate
independently substituted with probability `1/20`
([r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1, repaired form
`R1-R4`, **imported audited**). `R2 = {S in C_506 : ceil(6L/5) <= h < K}`,
`K = ceil(L sqrt(V^L))`, `V = 3307/3136`, at `L >= 400`.

For a block of the procedure of [r2-sup3-506.md](r2-sup3-506.md) Sec. 7.1:

* `Kguard(L) = L 2^{ceil(L/25)} + L` and `K <= Kguard` (imported audited);
* `Bcap_eff = min(Bcap, Kguard)`, and on `R2` one has `Bcap >= B >= h` and
  `h <= Kguard`, hence `Bcap_eff >= h`;
* `m = min(floor(n_b/U), 60 L Kguard(L))`, hence `m <= 60 L Kguard(L)`;
* `M_G` is the total multiplicity of a component `G` with `c_G <= 3`
  distinct windows, hence `1 <= M_G <= h`;
* `eps_C = eps_A = 1/1000` at the audited boundary evaluation
  ([r2-sup3-506.md](r2-sup3-506.md) Sec. 9.2, **imported audited**).

### 1.2 The weight clause, verbatim

From [r2-sup3-506.md](r2-sup3-506.md) Theorem 7.2 and Sec. 9.1
(**imported audited**, repairs `R1-R14` in force), per block:

```
(I_pair) sqrt(ln(4h/eps_C)/(2m))
         + (15/14) sqrt(ln(4hL/eps_A) h/(m M_G))  <= 1/(2hBcap_eff)
(I_tri)  sqrt(ln(4h/eps_C)/(2m))
         + 3 (15/14) sqrt(ln(8hL/eps_A) h/(m M_G)) <= 1/(2hBcap_eff)
```

with `Delta_round = 1/(2hBcap_eff)`. `(I)` denotes the conjunction. It is the
accuracy hypothesis of the minimal-multiple rounding (Lemma 6.5). The display
is non-strict, as in [r2-sup3-506.md](r2-sup3-506.md) Sec. 9.1, while Lemma 6.5
and Theorem 7.2 use the strict form `Delta < 1/(2hBcap_eff)`; write `(I^<)` for
the strict form. R-O2WI-1 (audit, 2026-12-22): the imported display is kept
verbatim and the rounding sentence is read under `(I^<)`; at equality the
rounding conclusion is not established.

### 1.3 Relation to the recorded obstruction

[x10-o2-support-506.md](x10-o2-support-506.md) Theorem 6.1 (**imported
audited** through `R-O2SU-1..7`) shows at `L = 400`, `h = 800, 1200, 1600`
that for every `m <= 60 L Kguard`, `M_G <= h`, `Bcap_eff >= h` the mass term
alone exceeds the threshold, with `t_C^2/Delta^2 > 19.5, 101.4, 326.4`. This
note re-derives that mechanism in the exact form `R(L,h)`, extends it to a
band and to the reference scale, and pins the exact extremal values.

## 2. The clause and its exact reduction

**Lemma 2.1 (the triple inequality is the binding one) [proved here].**
`(I_tri)` implies `(I_pair)`. Hence `(I) <=> (I_tri)`.

*Proof.* `3 sqrt(ln(8hL/eps_A)) >= sqrt(ln(4hL/eps_A))` because
`9 ln(8hL/eps_A) >= ln(4hL/eps_A)` (both logarithms are positive and
`8hL >= 4hL`). The first terms and the right-hand sides coincide. `[]`

**Lemma 2.2 (extremal parameters) [proved here].** Fix `L >= 400`, `h` and
`B >= h`. The ratio `(t_C + 3 t_T)/Delta_round` is decreasing in `m` and in
`M_G`, and increasing in `Bcap_eff`. Hence

```
(t_C + 3 t_T)/Delta_round  >=  R(L,h)
```

for every admissible `m <= 60 L Kguard`, `M_G <= h`, `Bcap_eff >= h`, where
`R` is Definition 2.3. The value `R(L,h)` is the infimum over this envelope, at
`m = 60 L Kguard`, `M_G = h`, `Bcap_eff = h`; the admissibility of the
envelope point is not asserted (`M_G = h` is not claimed attainable, cf.
`R-O2U-7`).

*Proof.* `t_C` and `t_T` are proportional to `m^{-1/2}`; `t_T` is also
proportional to `M_G^{-1/2}`; `Delta_round = 1/(2hBcap_eff)` is decreasing in
`Bcap_eff`. Each factor is used at its extremum. R-O2WI-2 (audit, 2026-12-22):
"with equality" is narrowed to the envelope value; `M_G = h` is a bound, not
an admitted parameter. `[]`

**Definition 2.3 (the extremal ratio) [definition].**

```
R(L,h) = 2 h^2 [ sqrt(ln(4000h)/(2 m_*))
                + (45/14) sqrt(ln(8000hL)/m_*) ],    m_* = 60 L Kguard(L),
```

where `4h/eps_C = 4000h` and `8hL/eps_A = 8000hL`.

**Corollary 2.4 [proved here].** If `R(L,h) > 1` then `(I)` fails for every
admissible `m`, `M_G`, `Bcap_eff` at `(L,h)`. If `R(L,h) >= 1` then the strict
form `(I^<)` fails; at `R(L,h) = 1` the non-strict display is not excluded by
this argument.

*Proof.* Lemma 2.2 and `Delta_round > 0`. R-O2WI-1 (audit, 2026-12-22): the
delivered `>=` was too strong for the displayed non-strict `(I)`; the strict
form is what Lemma 6.5 needs. `[]`

**Lemma 2.5 (monotonicity in `h`) [proved here].** For fixed `L`, `R(L,h)` is
strictly increasing in `h`.

*Proof.* `Kguard` does not depend on `h`; both square-root terms contain
`ln(const * h)` and are increasing, and the outer factor `2h^2` is increasing.
`[]`

## 3. The cap-band obstruction

**Theorem 3.1 (uniform band) [proved here; exact brackets computed].** For
every integer `L` with `400 <= L <= 575` and every `h in R2`,

```
R(L,h) > 1,
```

hence `(I)` fails for every admissible `m`, `M_G`, `Bcap_eff` at `(L,h)`.

*Proof.* By Lemma 2.5 it suffices to check `h = ceil(6L/5) = hmin(L)`. The
verifier computes rational brackets of `R(L,hmin(L))` for all `176` values of
`L` and certifies the lower bound `> 1` for each (`R` is increasing in each
logarithm, so the lower logarithm bounds give a valid lower bound of `R`).
`[]`

**Theorem 3.2 (the band's exact minimizer) [proved here; computed exact].**
Among the band instances,

```
R(551,662) in (1.2567, 1.2568),
```

and for every other `L` in `[400,575]`, `R(L,hmin(L)) > 1.2568`. Hence the
tightest instance of the band is `(L,h) = (551,662)`.

*Proof.* Exact rational brackets for all `176` values; the bracket for
`(551,662)` is inside `(1.2567,1.2568)` and every other lower bound exceeds
`1.2568`. `[]`

**Proposition 3.3 (the band stops). [proved here; computed exact].**

```
R(576,692) < 0.9308.
```

*Proof.* Exact rational brackets, `hmin(576) = 692`. `[]`

*Remark 3.4 (what the band is and is not).* By Lemma 2.5, for each `L` the set
of `h` with `R(L,h) >= 1` is exactly `[H_c(L), infinity) cap R2` for a
threshold `H_c(L)`. Theorem 3.1 says `H_c(L) <= hmin(L)` for `L <= 575`, and
Proposition 3.3 says `H_c(576) > 692`. It is not a band in `h` globally:
`R(L,h) -> infinity` as `h -> infinity` at fixed `L` (`h^2` against
`sqrt(ln h)`), so for every `L` there is a nonempty high-`h` region where
Corollary 2.4 applies. The exact thresholds `H_c(L)` are **open** beyond the
pinned instances.

## 4. The reference-scale obstruction

This section fixes the scale at which [r2-sup3-506.md](r2-sup3-506.md)
Sec. 9 evaluates `(I)`: `n = 30000 B^4 u/L` with `u = 3`, `Bcap = B`, and
`B = h`. It is the scale at which the tier cap is exactly `B`; whether it is
admissible depends on the unknown `N*` (as recorded in
[x10-o2-support-506.md](x10-o2-support-506.md) Sec. 1.3, repair
`R-O2SU-4`). A failure there is a failure at that scale, not automatically
at every `n >= C_0 N*`.

**Lemma 4.1 (exact `m` at `L = 400`, `h = 480`) [computed exact].** At
`u = 3`, `B = h = 480`, `n = 30000 h^4 u/L = 225 h^4`,
`n_b = 2985984000000`, `U = 1579` and

```
m_ref(400,480) = 1891060164,   cap(400) = 629155200000,
```

so the cap is inactive and `m_ref < 10^{-2} cap`.

**Lemma 4.2 (upper bound on the reference `m`) [proved here].** At
`u = 3`, `B = h`, `n = 30000 h^4 u/L`, one has `n_b >= 15000 h^4/L`, hence
`x = n_b L/192 >= 78 h^4 >= 16` and `U = floor(x^{1/4}) >= x^{1/4}/2`. With
`n_b <= 22500 h^4/L`,

```
m_ref <= 2 n_b^{3/4} (192/L)^{1/4} <= C_m h^3 / L,     C_m < 13680.
```

*Proof.* `floor(t) >= t/2` for `t >= 2`; `C_m^4 = 16 * 22500^3 * 192 <
13680^4` (checked exactly). `[]`

**Theorem 4.3 (reference-scale failure for every `L`) [proved here; exact
brackets computed].** For every integer `L >= 400`, at `h = hmin(L)`,
`B = h`, `u = 3`, `n = 30000 B^4 u/L`, for every `M_G <= h` and every
`Bcap_eff >= h`, the mass term alone exceeds the threshold:

```
t_C^2 / Delta_round^2
  >= 2 h^4 ln(4000h) / m_ref        (equality at Bcap_eff = h)
  >= (1/5700) L^2 ln(4800L)
  > 406        at L = 400, increasing in L.
```

Hence `(I)` fails at the reference scale, and `t_C/Delta_round > 20.1` for
every `L >= 400`.

*Proof.* Lemma 4.2 gives `2h^4 ln(4000h)/m_ref >= (2/C_m) h L ln(4000h)`.
Since `C_m < 13680` and `h >= 6L/5`,
`(2/C_m) h L >= (2/13680)(6/5) L^2 = L^2/5700`. The function
`L^2 ln(4800L)` is increasing for `L >= 1`, and the verifier certifies its
exact value at `L = 400` as `> 406` (`ln` bracketed below). R-O2WI-4 (audit,
2026-12-22): the first line is an inequality for `Bcap_eff >= h` (the mass
term does not depend on `M_G`); the delivered `=` was the value at
`Bcap_eff = h`. `[]`

**Proposition 4.4 (exact obstruction at the smallest instance) [computed
exact].** At `L = 400`, `h = 480`, `B = h`, `u = 3`, at the exact
`m_ref = 1891060164`, `M_G = h`, `Bcap_eff = h`:

```
R(400,480) in (185.14, 185.15).
```

The truth `A^{h-1}C` lies in `C_506 cap R2_open` at `L = 400`, `h = 480`
(imported audited, [r2-open-506.md](r2-open-506.md) Theorem 2.2), so the
instance is admissible in the class.

**Remark 4.5 (consistency with the audited support obstruction) [computed
exact].** At `L = 400`, `h = 800`, `m = cap`, the mass-only squared ratio is
in `(19.50, 19.51)`, reproducing the audited `19.5` of
[x10-o2-support-506.md](x10-o2-support-506.md) Theorem 6.1. The full ratio
`R(400,800)` is larger (`> 28`).

## 5. What this does and does not decide

1. **It does not prove `(I)`.** No parameter set in this note is certified to
   satisfy `(I)` by a new argument. (The audited table's holding rows at
   `L = 4000`, `B in {10^15, 10^18}` are imported, not reproved here.)
2. **It does not refute `(I)` universally.** The audited holding rows show
   that `(I)` holds on a genuine part of the class; the obstructions above
   are region statements. The exact set of parameters where `(I)` holds is
   **open**.
3. **It is not a lower bound on the weight accuracy.** `(I)` is a sufficient
   accuracy hypothesis of one rounding route. Another estimator might reach
   `Delta_round` accuracy; that is **open**.
4. **It does not construct a branch and does not decide `(SUP')`,**
   `(P-complete)`, `(P-sound)`, `X8'`, `O2`, `E13` or milestone 2. All stay
   **OPEN**.

## 6. Finite verifier

`python3 docs/research/verify_506_x10_o2_weightI.py` (standard library only;
`int`/`Fraction`; no floating point in any decision; no randomness; every
block fatal; a mutation block). It runs in a few seconds and well under
`1.5 GB` peak memory. Blocks:

* **A.** Logarithm brackets: `ln 2` contains `[2/3,7/10]`, width below
  `10^-50`, `ln(10^6) = 6 ln 10` consistency, monotonicity, a negative value.
* **B.** Pins: `Kguard(400) = 26214800`, `cap(400) = 629155200000`,
  `Kguard(551) = 4622123559`, `cap(551) = 152807404860540`,
  `Kguard(576) = 9663676992`, `cap(576) = 333976676843520`, the three
  `hmin` values, and `h = 480 in R2` at `L = 400`.
* **C.** The band: `R(L,hmin(L)) > 1` for all `176` values `L in [400,575]`;
  the pin `1.2567 < R(551,662) < 1.2568`; and every other band value is
  above `1.2568`.
* **D.** The boundary `R(576,692) < 0.9308`, and the monotonicity directions
  in `h`, `Bcap_eff`, `m`, `M_G` at `(551,662)`.
* **E.** The reference scale: `m_ref(400,480) = 1891060164`, `C_m < 13680`,
  the `m` bound at sampled `L`, the mass lower bound `> 1` at sampled `L`,
  `> 406` at `L = 400`, the exact pin `185.14 < R(400,480,m_ref) < 185.15`,
  and the support-note `19.5` consistency.
* **F.** Mutations, each a real semantic change whose assertion must fail:
  `eps_C = 1/100`, `eps_A = 1/100`, the pair factor in place of the triple
  `3`, `L = 576`, `h = 661`, `m` reduced by `10^12`, a wrong `Kguard`
  exponent, and an `m`-bound constant `6000` instead of `13680`.
* **G.** Statement fidelity: the four fragments of `(I)` occur verbatim
  (whitespace-normalized) both in [r2-sup3-506.md](r2-sup3-506.md) and in
  this note.

## Ledger

**Question.** At exactly `epsilon = 1/20`, under the #506 scope lock, in the
`O2`/`E13` setting: state the weight clause `(I)` exactly and prove it with
exact constants, or give the exact obstruction at the tightest instance.

**Result.** `(I)` is stated exactly (Sec. 1.2) and is equivalent to its
triple inequality (Lemma 2.1). Its extremal parameters are pinned (Lemma 2.2,
Definition 2.3). Two exact obstructions are proved: (i) the cap band
`400 <= L <= 575`, all `h in R2`, all admissible `m`, `M_G`, `Bcap_eff`, with
the exact band minimum at `(L,h) = (551,662)`, `R in (1.2567,1.2568)`
(Theorem 3.1, Theorem 3.2), and the boundary `R(576,692) < 0.9308`
(Proposition 3.3); (ii) the reference scale `n = 30000 B^4 u/L`, `B = h`,
`u = 3`, where for every `L >= 400` the exact `m` is bounded by
`C_m h^3/L`, `C_m < 13680`, and the mass term alone gives
`t_C^2/Delta^2 >= (1/5700) L^2 ln(4800L) > 406` at `L = 400` (Theorem 4.3),
with the exact instance `R(400,480) in (185.14,185.15)` (Proposition 4.4).
`(I)` is not proved and is not uniformly refuted.

**Epistemic class.** Reduction lemmas and the band/reference arguments:
**proved here**. `(I)` statement and the `R2` envelope: **imported audited**
(`r2-sup3`, `R1-R14`; `x10-o2-support`, `R-O2SU-1..7`). Exact numerical pins
and the `19.5` consistency: **computed exact**, evidence for the listed
instances only. No **computed float** is used for a decision. The exact set
where `(I)` holds, the weight estimate for another estimator, `(SUP')`,
`X8'`, `O2`, `E13`, milestone 2: **open**.

**Assumptions.** Exactly `epsilon = 1/20`; the #506 benchmark and scope lock;
`L >= 400`; `S in C_506 cap R2`; `eps_C = eps_A = 1/1000` at the audited
boundary; the envelope `m <= 60 L Kguard`, `M_G <= h`, `Bcap_eff >= h`. The
reference-scale statement is at `n = 30000 B^4 u/L`, whose admissibility
depends on the unknown `N*`.

**Evidence.** [r2-sup3-506.md](r2-sup3-506.md) Secs. 6.4, 7.2, 9.1-9.3 (with
`R1-R14`); [x10-o2-support-506.md](x10-o2-support-506.md) Sec. 6 and Theorem
6.1 (with `R-O2SU-1..7`); [r2-open-506.md](r2-open-506.md) Theorem 2.2;
[verify_506_x10_o2_weightI.py](verify_506_x10_o2_weightI.py), exact rational
brackets, all blocks fatal.

**Failed approaches.** None retried here. Not attempted: proving `(I)` by
sharpening the mass or proportion constants (the obstruction is at the
extremal parameters, so no constant improvement of the same terms can help
inside the obstructed region), and extending the cap band past `L = 575` at
`h = hmin(L)` (Proposition 3.3 shows the cap argument stops there).

**Recommended next packet.** Work the exact set where `(I)` holds: the
threshold `H_c(L)` of `R(L,h) >= 1`, the exact `m`-threshold
`m_*(L,h,M_G,Bcap_eff)` solving `(I)` with equality, and the behaviour at the
audited holding rows (`L = 4000`); separately, a weight estimator that does
not need `(I)` (the open alternative recorded by the support note). Neither
closes `O2` without a branch.

**Branch and commit.** `research/506-s50-o2weightI-20261222`, based on
`origin/optimal-noisy` at `a9b5ae67`; commit recorded on the branch.
