# Medium periodic stretches next to long ones, and genomes that are almost one run: a two-block existence test, flow at the head, and a length meter from letter counts; the two-branch proposer `XREP-RM` (#506, exactly `epsilon = 1/20`)

Status: research note; independently audited (PASS with repairs R-MD-1..R-MD-5, see [medium-and-dominant-runs-506-review.md](medium-and-dominant-runs-506-review.md)); repairs applied; not Lean-checked. 2026-12-24, written against `origin/optimal-noisy` at `8e35858c` (read-only clone, depth 80) and re-read against `0ceb3ca0`, at which `periodic-run-counts-506.md` and its audit are merged. It uses the merged and audited [list-completeness-map-506.md](list-completeness-map-506.md) (the map), [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) (`XREP`, `XREP′`, Lemma UNIT, Lemma FR, Theorem XR′, Corollary B1; audited, PASS with repairs R-XR-1..R-XR-7), [almost-constant-proposer-506.md](almost-constant-proposer-506.md) (Lemma S, Lemma V, Proposition D1-0 `ONEDEF0`), [tournament-composition-506.md](tournament-composition-506.md) (Theorem TC, raw completeness (B1)–(B4)) and [composition3-promise-506.md](composition3-promise-506.md) (`C_506(L)`, `X5`). It builds on the merged and audited note [periodic-run-counts-506.md](periodic-run-counts-506.md) (`XREP-R`, Theorem RR; audited, PASS with repairs R-PR-1..R-PR-5, [periodic-run-counts-506-review.md](periodic-run-counts-506-review.md)), whose definitions, lemmas and parameters it reuses in their audited form, and takes two of that note's open items: **MED** (medium stretches next to a long stretch of the same kind) and **DOM** (genomes that are almost entirely one run). No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]. [proved] means proved here, or composed here from cited results at their stated scope; a claim that rests on `periodic-run-counts-506.md` is marked "imported, audited" (audit R-MD-3). Links are relative to `docs/research/`.

## Plain-words summary

`XREP-R` rebuilds the genome's overlap map (one dot per stretch of `L - 1` letters, one arrow per read-length stretch, each with its count). A long run such as `A^1002` is a loop in that map. Everything around the loop is read exactly from short patterns, and one unknown whole number per loop (how many times the genome goes around it, the "winding") is solved at the end. Two cases broke it.

**MED: a medium run of the same kind.** Example: `A^1002` and `A^600` in one genome, reads of length 1000. `XREP-R` finds the arrows that leave the long run ("the run ends, then letter `b`") by counting the short pattern "about 40 `A`s, then `b`". The medium run ends with "about 40 `A`s, then `b′`", so `XREP-R` concludes that the long run can also be left by `b′`, and invents an arrow out of the long run that does not exist. Its balance check catches this and it gives up.

The fix needs no new kind of statistic. To ask "does the long run end with `b`?", count a pattern with **two blocks**: about 40 `A`s at the start of a read, and about 40 `A`s followed by `b` at the far end, 999 letters later. A medium run's end can match this only if, exactly one read length before it, the genome again shows about 40 letters in step with the same run. That is a rare coincidence (the condition is called ISO below). Once an arrow is known to exist, its count is not measured at all. It follows from bookkeeping at the arrow's head: whatever enters a dot must leave it, and every other arrow at that dot is already counted exactly. The two-block count is used only as a yes/no test, so it can be coarse, and the read cost grows by only about 8%.

The coordinator's idea was to count each medium run of every exact length `r` with two-block patterns at all `L` offsets and subtract. It is correct as an identity, but it is too expensive in the worst case. One existence test per arrow is enough.

**DOM: a genome that is almost one run.** Example: `A^4990` followed by 10 other letters. `XREP-R` solves the winding from "what share of positions lies in the run". When the run is 99% of the genome, the method's small yardstick error is multiplied by about 100, the winding comes out more than one lap off, and `XREP-R` returns a wrong genome.

The fix is a **length meter**. In every read, count how many letters are `C` (corrected for noise), averaged over the read. The average over all reads is (number of `C`s in the genome)/(genome length). The number of `C`s is known exactly from the map: `C` does not occur in the run, so all `C`s sit in the part that was read exactly. So the meter gives the genome length directly. This works whenever some letter occurs in the genome but in none of the repeating words. For a single run whose word uses every letter, the same works with any letter whose share differs from its share in the run's word, "corrected by the run's own share". How many reads does this need? The length must be found to within less than one lap, that is to about `1/(2h)` relative precision. One read gives `L` letters, so its noise is about `1/L`. The cost comes out at about `370 H^4/L` reads, where the scale `H` is less than `2h`. That is exactly the scale of the benchmark's guaranteed number of reads (`c_B h^4 u/L`), so it fits in the budget with a constant of about `10^9`. This is the long-genome version of the one-defect method `ONEDEF0`: count one letter, averaged over every position of every read.

What is proved:

1. **Lemma TB** (two-block test): the two-block count equals the true arrow count exactly when ISO holds; otherwise it is off by exactly the number of "shadowed" medium runs. Checked on more than 570,000 small cases.
2. **Lemmas HF, MK′, GI′**: arrow counts by flow at the head, and `XREP-R`'s start and winding identities, all without `XREP-R`'s ban on medium runs.
3. **Lemma LM** (length meter): the exact identities, a variance bound, and rounding margins for two routes. Route A uses a letter absent from every repeating word, for any number of runs. Route D uses one repeating word and a letter whose share is off.
4. **Theorem RM**: the two-branch proposer `XREP-RM` is raw-complete in worst-case `O(nL)` time with the same read constant as `XREP-R`, `6 x 10^10`, and failure at most `2^-u`. Branch `s` solves windings as `XREP-R` does. Branch `m` uses the meter. Branch `s` covers all of `XREP-R`'s class plus MED-type genomes. Branch `m` covers DOM-type genomes at every length above one read: every genome with one homopolymer run, every genome with a letter outside all repeating words, and one-run genomes with an off-share letter above an explicit length threshold. The time bound uses `XREP-R`'s audited bookkeeping: the relay estimate of each short piece is made at most once per block and reused (audit R-MD-1).
5. Explicit members at `L = 1000` outside every existing row: `MED`, `MED3`, `DOM`, `DOM2`, `DOM4`.

What stays open (§7): a medium run "in step with" another stretch exactly one read before its end (`SHADOW`); long and medium runs whose outer contexts agree for more than about 40 letters (`SAMECTX`); a dominant run whose word has the same letter shares as the rest (`BAL`); two or more runs with one dominant when every letter is used by some run word (`TWO`); and `h = L`.

## 0. Conventions

As in [periodic-run-counts-506.md](periodic-run-counts-506.md) §0 [imported, audited: periodic-run-counts-506-review.md, PASS with repairs R-PR-1..R-PR-5] and the `XREP` note §0. `L >= 400` unless said otherwise, `lambda = L - 1`. A truth `S` is a primitive circular word of length `h > L` over `{A, C, G, T}`. `F_x = S[x, x + lambda)` and `W_x = S[x, x + L)`, and `c(Q)` counts cyclic occurrences. `G_S` is the order-`lambda` de Bruijn multigraph of `S`. `k_S = k_S(h) = min(klog(h), floor(L/2))`, and the algorithm uses `k = k(H) >= k_S` at every scale `H >= h`. `M = 4`. The channel is `K(a|a) = 19/20`, `K(b|a) = 1/60`. The inverse channel is `M(w, y)` (`59/56` or `-1/56`), with `rho = 3307/3136` and `R = 59/56`. The Bernstein form `B(r, e, X)` and `c_B >= 1/52500` are as in the `XREP` note §0.

Imported from `periodic-run-counts-506.md` [imported, audited: periodic-run-counts-506-review.md, PASS with repairs R-PR-1..R-PR-5], unchanged:

* **Matches.** Fix a primitive `P` of length `p`. A maximal `P`-match is an arc `[s, e)` with a phase `phi` such that `S[s + i] = P[phi + i]` for `i < e - s`, with breaks at both ends. Its length is `r = e - s`, and its end phase is `psi = phi + r mod p`. Its *frame* is the assignment "position `y` has phase `phi + (y - s) mod p`" along the arc and a little beyond. Two distinct maximal matches overlap in fewer than `p` positions, and two in the same frame are separated by at least one break letter [proved: an overlap of `p` letters would make two rotations of `P` equal].
* **Run windows** at threshold `tau = p_R(L) = floor((L - 1 - floor(L/2))/2)`: a `lambda`-window whose smallest period is at most `tau`. It belongs to the *run class* `P_j` (least rotation of its period word) and has a phase `phi`. Its phase windows are `F_{j,phi} = P_j^inf[phi, phi + lambda)`, its phase `k`-mers are `kappa_{j,phi}`, and `K_j` is the set of distinct phase `k`-mers. `p_j = |P_j|`, `P = sum_j p_j`, `J` is the number of run classes. A match is *long* if `r >= lambda`. Cycle arrows (both ends run windows) are the `P_j`-periodic `L`-windows (Lemma ST(1)). Breaking arrows go from a phase window to a non-run head, and entering arrows from a non-run tail to a phase window (Lemma ST(2)). Lemma ST(3): every phase `k`-mer occurs. Lemma ST(4): under (R6), at most `h` phase windows.
* **Flow** (Lemma FL): `alpha_{j,phi} = w_j + Delta_{j,phi}`, with one unknown integer `w_j` per class. `beta`, `epsilon`, `Delta` come from the breaking and entering counts.
* **Lemma SC** (self-consistent winding) and the dominance condition (R4): `Omega + P/(2D′) <= 23`.
* **`XREP′`'s certificates and counts**: Lemma XR1, Lemma FR (counts from ratios; `eps′ = 1/(50H)`), Lemma UNIT. These are merged and audited.

New notation.

* A **medium match** of `P` is a maximal `P`-match of length `r in [k, lambda - 1]` (at the cap `k` in use).
* **Shadowed.** A medium match `[s, e)` with end phase `psi` is *shadowed at `k`* if `S[e - lambda + i] = P[psi - lambda + i]` for every `i < k`. In words: the `k` letters that start exactly `lambda` positions before the match's end agree with the match's own frame.
* **ISO_P(k)**: no medium match of `P` is shadowed at `k`.
* **The two-block pattern** `B_{phi,b}`, for `b != P[phi + lambda]`, puts `P^inf[phi, phi + k)` on columns `0..k-1` and `P^inf[phi + lambda - k, phi + lambda) b` on columns `lambda - k..lambda`. It has at most `2k + 1` points. It is the first `k` and the last `k + 1` letters of the breaking arrow `F_phi b`.
* **Length meter.** For a letter `b` and a run class with `n_b` copies of `b` in `P_j`, `L′ = p_j floor(L/p_j)`. The meter statistic of a read `Y` is `Z_b(Y) = (1/L′) sum_{c < L′} M(b, Y[c])`. `f_b = c(b)` is the letter count of `S`. For one class (`J = 1`, `p = p_1`), put `delta_b = p f_b - n_b h`, `d_s = (# b in S[s, s + L′))/L′ - n_b/p`, and `V_b = (1/h) sum_s d_s^2`. A letter is *absent* if it occurs in `S` and in no `P_j`.

## 1. MED: medium stretches next to long ones

### 1.1 What breaks in `XREP-R`

`XREP-R` reads the count of a breaking arrow `F_phi b` from the `(k+1)`-mer `kappa_{phi + lambda - k} b` (its Lemma PC(4)). That `(k+1)`-mer occurs once at the end of every match of length at least `k` with end phase `phi + lambda` and end letter `b`, the medium ones included. [proved; verifier [A]: the excess equals the number of such medium ends in all 3,129,246 tested `(phi, b)` pairs; it is positive in 286,664 of them, against 93,985 (exactly the shadowed ones) for the two-block pattern below] The excess is spurious: `XREP-R` invents an arrow to a string that does not occur in `S`, and its flow test refuses. At `MED` (§6) the end pattern `A^40 b′` counts 1 while the arrow `A^999 b′` has count 0, and `XREP-R` stops at "flow" [numerical; verifier [G] of `periodic-run-counts-506.md`, and [G] here with `XREP-R`'s end pattern switched back on].

The other short-pattern counts of `XREP-R` survive medium runs, as Lemmas MK′ and GI′ show: the start test, the entering arrows (read from non-run tails), and the class sums `G_j`.

### 1.2 The two-block test

**Lemma TB (two-block count).** [proved; verifier [A]: every primitive binary word with `h <= 11`, every primitive ternary word with `h <= 7`, 80 planted words, every primitive `P` of length at most 3 (binary) or 2 (ternary) or six fixed `P`, every `3 <= L < h`, every `1 <= k <= lambda - 1`. That is 571,305 `(S, P, L, k)` cases and 3,129,246 `(phi, b)` pairs, with no mismatch. In 83,831 cases a medium match exists and ISO still holds, 12,000 of them with a long match as well.] Let `P` be primitive, `h > L`, `1 <= k <= lambda - 1`, `phi in Z_p` and `b != P[phi + lambda]`. Then

`c(B_{phi,b}) = c(F_phi b) + sigma(phi, b)`,

where `sigma(phi, b)` is the number of medium matches shadowed at `k` with end phase `phi + lambda` and end letter `b`. Consequently:

1. `c(B_{phi,b}) = c(F_phi b)` for every `phi` and `b` iff ISO_P(k);
2. ISO_P(k) implies ISO_P(k′) for every `k′ >= k` (monotone);
3. if no maximal `P`-match has length in `[k, lambda - 1]` (`XREP-R`'s GAP_P(k)), then ISO_P(k) holds.

*Proof.* Every occurrence of `F_phi b` is an occurrence of the sub-pattern `B_{phi,b}`. Let `x` be an occurrence of `B_{phi,b}`. Use the frame in which position `y` has phase `phi + (y - x)`. The letters at `[x + lambda - k, x + lambda)` agree with that frame and `S[x + lambda] = b != P[phi + lambda]`, so a maximal match `m` in this frame ends exactly at `e = x + lambda`. Its length is at least `k`. If its length is at least `lambda`, then `m` contains `[x, x + lambda)`, and `x` is an occurrence of `F_phi b`. Otherwise `m` has length `r in [k, lambda - 1]`, so it is medium. Its end phase is `phi + lambda`, its end letter is `b`, and `S[e - lambda + i] = S[x + i] = P[phi + i]` for `i < k` (the left block), so `m` is shadowed. Then `x` is not an occurrence of `F_phi b`, because `m` starts at `s = e - r >= x + 1` and `S[s - 1]` breaks the frame inside `[x, x + lambda)`. Conversely, a shadowed medium match ending at `e` with these phase and letter values makes `x = e - lambda` an occurrence of `B_{phi,b}`: the left block by shadowing, the right block because `r >= k`. The map `x -> m` is one to one (`x = e - lambda`). All positions `x, ..., x + lambda` are distinct because `h > L`. (1) is immediate. (2): a medium match at `k′` (length at least `k′ >= k`) is medium at `k`, and its `k′`-block contains its `k`-block, which already disagrees with the frame. (3): there are no medium matches. ∎

So the coordinator's diagnosis was right: start and end contexts separate medium from long stretches, and a second block one read length away does it with `2k + 1` points. What is new is that **only the yes/no question needs the two-block pattern**.

### 1.3 Counts by flow at the head

**Lemma HF (head flow).** [proved; verifier [B]: 32,103 `(class, phi, b)` triples on every primitive binary word with `h <= 12` and on 453 planted words, 1,621 of them with the head shared by a non-run tail] Let `F_phi` be a phase window and `b != P[phi + lambda]`, and let `H = F_phi[1, lambda) b` be the head of the breaking arrow. Then

`c(F_phi b) = c(H) - sum_{x != P[phi]} c(x H)`,

and every tail `x H[0, lambda - 1)` with `x != P[phi]` is a non-run window.

*Proof.* The in-multiplicity of `H` in `G_S` is `c(H)`. Its in-arrows are the `L`-windows `x H`, and `x = P[phi]` gives `F_phi b`. The other tails are `x P^inf[phi + 1, phi + lambda)` with `x != P[phi]`, which are non-run by the mirror of Lemma ST(2). ∎

`H` is non-run, so `XREP′`'s certificate argument gives its out-arrows, and hence `c(H)`, exactly. The other in-arrows of `H` have non-run tails and are also read exactly. So a breaking arrow needs only its existence from the two-block test. Its count follows from integers already reconstructed.

### 1.4 The rest of `XREP-R` without GAP

`XREP-R` used GAP in three more places: its Lemma MK, Lemma GI and condition (R6). All three survive without it.

**(R6+)** For distinct run classes `j != j′`, no long `P_j`-match overlaps a maximal `P_{j′}`-match of length at least `k_S` in `k_S` or more positions.

**Lemma GI′.** [proved; verifier [B]: 6,402 class identities, 3,050 of them with medium matches] Assume (R6+) at a length at most `k`. Then the `K_j` are pairwise disjoint, and with `G_j = sum_{kappa in K_j} c(kappa)` and `R_j` the total count of non-cycle arrows whose first `k` letters lie in `K_j`:

`G_j = p_j w_j + sum_phi Delta_{j,phi} + R_j`, `h = H_nc + sum_j (p_j w_j + sum_phi Delta_{j,phi})`, and `D′ := h - sum_j G_j = H_nc - sum_j R_j`.

*Proof.* `sum_{kappa in K_j} c(kappa)` is the total count of the arrows whose prefix lies in `K_j`, each arrow counted once. A class-`j` cycle arrow has its prefix in `K_j`, and the `p_j` of them total `p_j w_j + sum Delta` (Lemma FL). Suppose `kappa in K_j ∩ K_{j′}`. It occurs inside a long `P_j`-match (Lemma ST(3)), and that occurrence lies in a maximal `P_{j′}`-match of length at least `k`, so the two matches overlap in at least `k >= k_S` positions, which (R6+) forbids. So the `K_j` are disjoint. Every other arrow with prefix in `K_j` is non-cycle, because a cycle arrow of class `j′` has its prefix in `K_{j′}`. These arrows are counted in `R_j`, including those inside medium matches. The last two identities sum all arrows and subtract. ∎

**Lemma MK′.** [proved; verifier [B]: 1,179 word-length pairs at the low threshold, every phase `k`-mer count at least twice the number of matches of length at least `lambda - 1` and above `c*`] At `tau = p_R(L)` and `k <= floor(L/2)`, if some class has a long match, every phase `k`-mer of that class has count at least `2 T′` and larger than `c*`. Here `T′` is the number of its maximal matches of length at least `lambda - 1`, and `c*` is the least count of a non-run window. Under (R1), the least `k`-mer count of `S` equals `c*` and is attained only by `k`-mers that are not phase `k`-mers.

*Proof.* A match of length `r >= lambda - 1` contains `r - k + 1 >= lambda - k >= 2 p_R >= 2p` consecutive start positions whose `k`-mer is in the match, so at least 2 of each phase. So `N_phi >= 2 T′`. The window `b P^inf[phi_0, phi_0 + lambda - 1)` at the start of a long match is non-run (mirror of ST(2)), and each of its occurrences starts a distinct match of length at least `lambda - 1`. So `c* <= T′ < 2T′ <= N_phi`. The rest is `XREP-R`'s argument: a non-phase `k`-mer starts only non-run windows, and the certificate of a window of count `c*` (R1) extends to a `k`-mer of count `c*`. ∎

### 1.5 Cost

The existence test needs every `B_{phi,b}` estimate within `eps_B = 1/(4H)`: count at least 1 means frequency at least `1/h >= 1/H`, and count 0 means frequency 0. So `m_B = B(2k + 1, 1/(4H), 24576 H)` reads, on a fixed family of at most `3P <= 3h` patterns (failure at most `3h * 2/(24576 H) <= 2^-12`). The precision `1/(4H)` instead of `eps′ = 1/(50H)` saves a factor `(50/4)^2 = 156`. So `m_B` is about `rho^k/156` times `XREP-R`'s reveal sample `m_E`, which is about `1/42` of `m_E` at the worst point `L = 404`, `k = 30` [numerical; verifier [D]]. With at most 3 tests per phase window and at most `2H` vertices, the work term is `3V((2k + 1) m_B + (2k + 3)^2)`. The total read constant grows by a factor `1.082` at the worst point (§4).

## 2. DOM: genomes that are almost one run

### 2.1 Why `XREP-R`'s solve fails, and what precision is needed

[proved, imported, audited: `periodic-run-counts-506.md` Lemma SC] For one class, `h = D′ + G` with `D′` an exact integer and `G/h` estimated to `p eps′`. The solve reads `h` with relative error about `x = P/(50 D′)`. The winding `w` up to `h/p` must be read to absolute error `< 1/2`, so `h` must be known to within `p/2`, that is to relative precision `p/(2h)`. When the run is almost everything, `D′/h` is tiny, `Omega = G/D′` is large, and the error is about `(Omega + 1)/50` laps. At `DOM` (`D′ = 47`, `G = 4953`, `H = 8000`) the worst-case error is `1.33` laps [proved arithmetic; verifier [C]], and the oracle returns a wrong word [numerical; verifier [G]].

### 2.2 The length meter

**Lemma LM (length meter).** [proved; verifier [C]: the identities and the exact variance on 396 planted small words (six period words, `L <= 12`, 224 of them with `p = 1`); the margins on 4000 random `(h, p, delta)` and `(h, f)` with both error signs, worst `|h^ - h|/p = 0.3453 <= 4/11` (route D) and `|h^ - h| = 0.3335` (route A)] Let `S` have run classes `P_1, ..., P_J` at threshold `tau`, and use the notation of §0.

1. *(Mean.)* For any letter `b` and any `L′ <= L`, `E Z_b = f_b/h` for a uniformly placed noisy read.
2. *(Variance.)* `Var Z_b <= (rho - 1)/L′ + (1/h) sum_s (cnt_b(s)/L′ - mu)^2` for every constant `mu`, where `cnt_b(s)` is the number of `b`s in `S[s, s + L′)`.
3. *(Route A: an absent letter, any `J`.)* If `b` occurs in no `P_j`, then `f_b = sum_{non-cycle e} c(e) [e[0] = b]`, an integer that `G_S` minus its cycle arrows determines. With `L′ = L` and `mu = 0`, `Var Z_b <= (rho - 1)/L + f_b^2/(hL)`. If `|z^ - f_b/h| <= f_b/(3h^2)` and `h >= 2`, then `h^ = f_b/z^` satisfies `|h^ - h| < 1/2`.
4. *(Route D: one class, an off-share letter.)* If `J = 1` (period `p`, `n_b` copies of `b` in `P_1`), then `delta_b = p f_b - n_b h = p F_b - n_b C`. Here `F_b = sum_{non-cycle e} c(e)[e[0] = b] + sum_{phi : P[phi] = b} Delta_phi` and `C = H_nc + sum_phi Delta_phi` are integers determined by `G_S` without its winding, so `delta_b` does not depend on `w`. Also `delta_b = p sum_s d_s`, and `d_s = 0` for every `s` whose `L′`-window lies inside a long match. If `delta_b != 0`, `L′ V_b <= delta_b^2`, `p <= h/4` and `|z^ - f_b/h| <= |delta_b|/(3h^2)`, then `h^ = delta_b/(p z^ - n_b)` satisfies `|h^ - h| <= 4p/11 < p/2`. If only `p < h/2`, the same computation gives `|u| <= p/(3h) < 1/6` and `|h^ - h| <= 2p/5 < p/2`. So `w = round((h^ - C)/p)`.
5. *(Homopolymer classes.)* If `J = 1`, `p = 1` and `delta_b != 0`, then `L′ V_b <= delta_b^2/h`. So route D's condition holds at every `h >= 1`.

*Proof.* (1) Lemma S(a), column by column. (2) Given the start, the `L′` columns are independent, and `Var(M(b, Y) | x) = rho - 1 = 171/3136` if `x = b`, `59/3136` otherwise (Lemma S(b)). So `Var(Z_b | s) <= (rho - 1)/L′`, and `Var(E[Z_b | s]) <= E_s (cnt_b(s)/L′ - mu)^2`. (3) Every position whose `L`-window is a cycle arrow carries a letter of some `P_j`. So the `b`s sit at non-cycle positions, and each is counted once by its own arrow. `cnt_b(s) <= f_b` gives `sum_s (cnt_b(s)/L)^2 <= (f_b/L) sum_s cnt_b(s)/L = f_b^2/L`. For the margin: `h^ = h/(1 + u)` with `|u| <= h (f_b/(3h^2))/f_b = 1/(3h)`, so `|h^ - h| <= (1/3)/(1 - 1/(3h)) < 1/2` for `h >= 2`. (4) By Lemma FL and GI′(2), `f_b = F_b + n_b w` and `h = C + p w`, so `p f_b - n_b h = p F_b - n_b C`. Each position lies in `L′` windows, so `f_b = sum_s cnt_b(s)/L′` and `delta_b = p sum_s d_s`. A window of length `L′` (a multiple of `p`) inside a `P`-periodic stretch holds exactly `n_b L′/p` letters `b`. For the margin: `p z - n_b = delta_b/h` exactly (`z = f_b/h`), so `h^ = h/(1 + u)` with `|u| = p |z^ - z| h/|delta_b| <= p/(3h) <= 1/12`, and `|h^ - h| <= (p/3)/(11/12) = 4p/11`. If only `p < h/2`, then `|u| <= p/(3h) < 1/6` and `|h^ - h| <= (p/3)/(5/6) = 2p/5`. (5) With `p = 1`, every `d_s` has the sign of `delta_b` (`d_s = -#(non-b)/L` if `b = P`, `+cnt_b/L` otherwise) and `|d_s| <= |delta_b|/L`. So `sum d_s^2 <= (|delta_b|/L) |delta_b|`, and `L V_b <= delta_b^2/h`. ∎

`delta_b` measures how far the letter share of `b` in the genome is from its share in the run's word. Since the run part is known to have share `n_b/p` exactly, the genome length follows from `f_b/h = n_b/p + delta_b/(p h)`. [proved, (4)] In plain terms: `delta_b = 0` for every letter means that the non-run part has exactly the run word's letter shares, and only then is the meter blind.

**Route D's threshold.** Route D's condition `L′ V_b <= delta_b^2` is equivalent to `h >= h*_b := L′ sum_s d_s^2/(p^2 (sum_s d_s)^2)`. Both sums involve only windows that are not inside long matches, so `h*_b` depends on `S` near its non-run part and not on the winding [proved, (4)]. The algorithm picks `b* = argmax delta_b^2/sum d_s^2` (ties: first in `A < C < G < T`), the letter with the smallest threshold, and this is computable from `G_S` without `w` [proved]. At `DOM4` (§6, period `ACGT`, every letter used) `h*_b <= 0.078` for every letter with `delta_b != 0` [numerical]; route D is exercised on small `ACGT` members (80 oracle runs, verifier [E]) [numerical].

### 2.3 Precision and read cost

**Proposition LM-cost.** [proved; verifier [C] for the inequality on a grid, [D] for the constant] For either route, put `sigma^2 = (rho - 1 + delta^2)/L′` (route D, with `delta = delta_b` and `L′ V_b <= delta^2`) or `sigma^2 = (rho - 1)/L + f_b^2/(hL)` (route A), and `e = |delta|/(3h^2)` or `f_b/(3h^2)`. The Bernstein requirement is `(2 sigma^2 + (2/3)(R + 1) e)/e^2 * ln X <= (18 rho h^4/L′ + 2(R + 1) h^2) ln X`, uniformly in `delta >= 1` or `f_b >= 1`. With `L′ >= (L + 1)/2` (which holds for `p <= (L - 1)/2`), the sample

`m_D = ceil((36 rho H^4/L + 2(R + 1) H^2) * 0.6932 * bitlen(8192))`

meets it for one fixed statistic with failure at most `2^-12`. Per read the meter costs `4L` operations (all four letters at once).

*Is it within the budget?* By `X5(2)`, `n >= c c_B h^4 u/L`, and the scale satisfies `H < 2h` at `H_0`. The term `4 L m_D` contributes at most `(2/3) * 52500 * 16 * 4 * 36 rho * 0.6932 * 14 = 8.25 x 10^8` to `Need`, uniformly in `L` and `H` [proved arithmetic; verifier [D]]. So the meter needs a read constant of order `10^9`, far below `XREP-R`'s `6 x 10^10`. The reason: the yardstick `N* ~ h^4/L` comes from telling apart two circles of adjacent lengths that differ in one letter ([gap-elimination-markers-506.md](gap-elimination-markers-506.md) §6, via [almost-constant-proposer-506.md](almost-constant-proposer-506.md) Lemma R). That is exactly the precision the meter needs, `1/(3h^2)` in a frequency, at per-read variance about `1/L` [judgement on the reason; the arithmetic is proved]. In the packet's words, the placement average has variance about `1/(nL)` per read position, and `n` reads of `L` positions each give `1/(3h^2)` once `n` is about `18 rho h^4/L′`.

### 2.4 Which DOM-type genomes are covered

**Proposition DOM-COV.** [proved from Lemma LM and Theorem RM; witnesses numerical] In the presence of (R1), (R2), ISO, (R5), (R6+) and `C_506`, branch `m` of `XREP-RM` lists:

* every `S` with `J >= 1` and some absent letter (route A), whatever the dominance and the number of classes (for example `DOM`, `DOM2`);
* every `S` with `J = 1` and `p = 1` (one homopolymer class), at every `h > L`, by route A: a primitive `S` with a homopolymer class `P` contains a letter other than `P`, and that letter lies in no `P_j` (Lemma LM(5) shows that route D would also work, but the algorithm never reaches it);
* every `S` with `J = 1` and some `delta_b != 0` at `h >= h*_b` (route D; for example `DOM4`).

It fails exactly on these, among the genomes that meet the other clauses:

* `J = 1`, every letter of `S` in `P_1`, and `delta_b = 0` for every `b` (balanced composition, witness `BAL`), or `h < h*_b` for every `b` with `delta_b != 0` [judgement: rare; not searched];
* `J >= 2` with every letter of `S` in some `P_j` (witness `TWO`).

When the dominance condition (R4) holds, branch `s` covers these too (Theorem RM). So the DOM gap is now: dominance fails, and either the composition is balanced (`J = 1`) or every letter is used by some run word (`J >= 2`). There is **no upper bound on `h`** in the covered cases. The `h = L` analogue is `ONEDEF0` (Proposition D1-0), which uses the same single-letter, all-positions statistic, and this note does not change `h = L`.

## 3. The class and the algorithm

### 3.1 The class

**Definition.** For `L >= 400` and `tau = p_R(L)`, let `H_RMbase(L)` be the set of `S in C_506(L)` with `h > L` such that, with `k_S = k_S(h)` and run windows at threshold `tau`:

* **(R1)** every non-run `lambda`-window `F` contains a contiguous `Q` with `|Q| <= k_S` and `c(Q) = c(F)`;
* **(R2)** every non-run `lambda`-window occurs at most `M = 4` times;
* **(R3M)** ISO_{P_j}(k_S) for every run class: no medium match of a run class is shadowed;
* **(R5)** if `J >= 1`, the counts of the non-cycle arrows have gcd 1;
* **(R6+)** as in §1.4.

Then:

* `H_RMs(L) = H_RMbase(L) ∩ {(R4) if J >= 1}` (branch `s`);
* `H_RMm(L) = H_RMbase(L) ∩ {J = 0, or (L*)}` (branch `m`), where **(L*)** means that some letter occurs in `S` and in no `P_j`, or `J = 1` and some letter `b` has `delta_b != 0` and `L′ V_b <= delta_b^2`;
* `H_RM(L) = H_RMs(L) ∪ H_RMm(L)`.

For `L < 400` all are empty. Every clause is a property of `S` and `L` alone. `C_506` membership is decided by the compacted BEST count (`XREP` note Corollary B1).

**Lemma MONO′.** [proved] (R1), (R3M), (R4) and (R6+) at `k_S` imply the same at every `k` with `k_S <= k <= floor(L/2)`. (R1) by `XREP` Lemma XR1(3). (R3M) by Lemma TB(2). (R4): `G_j` counts the positions whose `k`-mer is a phase `k`-mer of `P_j`, which does not grow with `k`, so `D′` does not shrink and `Omega` does not grow. (R6+): the overlap bound only weakens, and fewer matches reach length `k`. (R2), (R5) and (L*) do not involve `k`.

**Proposition CONT′.** [proved] `H_RR(L) ⊆ H_RMs(L)` (imported class `H_RR` of `periodic-run-counts-506.md`), and `H_XR′(L) ⊆ H_RMs(L) ∩ H_RMm(L)`.

*Proof.* `H_RR` asks GAP for every run class, which gives ISO (Lemma TB(3)) and makes every match of length at least `k_S` long, so (R6) gives (R6+). Its other clauses are (R1), (R2), (R4), (R5). `H_XR′ = H_RR ∩ {J = 0}` (imported Proposition CONT), and `J = 0` satisfies branch `m`'s condition. ∎

### 3.2 The algorithm `XREP-RM`

**Parameters at scale `H`** (`H = 2^j L`, `j >= 1`): those of `XREP-R` (`k = k(H)`, `eps_T`, `eps′ = 1/(50H)`, `N_c`, `m_T`, `m_R`, `m_E`, vertex cap `V = 2H`, `tau = p_R(L)`), and

* `m_B = B(2k + 1, 1/(4H), 24576 H)`, `m_D = ceil((36 rho H^4/L + 2(R + 1) H^2) * 0.6932 * 14)`;
* `N_blk = N_c + m_T + m_R + m_E + m_B + m_D`;
* `W_blk = W_blk(XREP-R) + 3V((2k + 1) m_B + (2k + 3)^2) + 4 L m_D + 16 V L`, where `W_blk(XREP-R)` includes the rounding term `16 M (k + 2)^2 (4V + 1)` (R-PR-2).

**Algorithm `XREP-RM`, branch `s` or `m`** (inputs `n`, `L`, `u`, reads; no `B`, no `h`). It is `XREP-R` (§4 of [periodic-run-counts-506.md](periodic-run-counts-506.md)) with these changes. `XREP-R` is taken in its audited form (repairs R-PR-1..R-PR-5 of its audit). In particular, relay estimates are memoised by `k`-mer: the relay estimate of a `k`-mer is computed at most once per block and then reused. A phase window takes its relay array `(r(kappa_phi), ..., r(kappa_{phi + lambda - k}))` from the estimates of its class's distinct phase `k`-mers, also when it is first discovered as the child of another vertex; as in `XREP-R`'s step 1(d), a discovered run window takes no inherited array. Every other discovered vertex, also a child of a run vertex, inherits `(a_F[1..], relay mean of its last k-mer)` from its parent (audit R-MD-1). Each block now has two more sub-samples, the two-block sample (`m_B` reads) and the meter sample (`m_D` reads).

* (d) *Run vertex* `F = F_phi` of class `P`. For each `b != P[phi + lambda]`: `y^` = the two-block sample mean of `X_{B_{phi,b}}`. Record the breaking arrow `(F, b)` iff `y^ > 1/(2H)`, and discover `F[1, lambda) b` with the array `(a_F[1..], relay mean of its last k-mer)`. No count is estimated.
* (e) *Counts.* Apply `XREP′`'s reconstruction from ratios (Lemma FR) to the recorded arrows with **non-run tails** only, and stop (⊥) if a count exceeds `M`. Then, for each recorded breaking arrow with head `H`, set its count to `c(H) - (sum of the reconstructed counts of non-run-tail arrows into H)`, where `c(H)` is the total out-count of `H`. Stop if that is not positive.
* (f) *Windings.* `beta`, `epsilon`, `Delta`, `R_j`, `H_nc`, `C = H_nc + sum Delta` and `D′` as in `XREP-R`. Branch `m` does not apply `XREP-R`'s test '⊥ unless `D′ > 0` and `Z^ > 0`'. On members `D′ >= 1` anyway, by Lemma MK′.
  * **Branch `s`:** `XREP-R`'s self-consistent solve.
  * **Branch `m`:** if `J = 0`, nothing to do. Otherwise, if some letter occurs among the non-cycle arrows' first letters and in no `P_j` (route A, the first such letter `b`): `f_b` is that count; `z^` is the meter-sample mean of `Z_b` with `L′ = L`; `h = round(f_b/z^)` (⊥ if `z^ <= 0`); and `w_j = round((g^_j h - sum Delta_j - R_j)/p_j)`. Else, if `J = 1` (route D): compute `delta_b = p F_b - n_b C` and `S_b = sum_{non-cycle e} c(e) d_b(e)^2` exactly, where `d_b(e) = (# b in e[0, L′))/L′ - n_b/p`. Let `b*` maximise `delta_b^2/S_b` over `delta_b != 0` (ties: first in `A < C < G < T`; ⊥ if none). Then `z^` is the meter-sample mean of `Z_{b*}` with `L′ = p floor(L/p)`, `h^ = delta_{b*}/(p z^ - n_{b*})` (⊥ if the sign is wrong), and `w = round((h^ - C)/p)`. Else ⊥.
  * Then the cycle arrows with multiplicities `w_j + Delta_{j,phi}`, as in `XREP-R`.
* (g) *Circuit* and the vote as in `XREP`.

Every estimate is an exact rational combination of integer counters. The meter's per-read value is `(59 m - (L′ - m))/(56 L′)` with `m` the number of read letters equal to `b`.

## 4. Theorem RM

**Proposition SC-RM (constants).** [proved; verifier [D]] With `c_RM = 6 x 10^10`: for `L >= 400`, `h > L`, `B >= h` and `n >= c_RM N*(B, L, 2^-u)`, the least `H_0 = 2^j L >= h` is affordable for `XREP-RM`. `Need(L, j) = (2/3) 52500 max(W_blk, N_blk L)/h_min^4` as in `XREP`'s Proposition SC′.

* *Exact range* `H < 12800`: the maximum is `5.77500 x 10^10`, at `L = 404`, `j = 1`, `k = 30` (with the rounding term; it changes the value by `9.5 x 10^-9` relative). That is `1.0819` times `XREP-R`'s `5.33806 x 10^10` there.
* *Majorant region* `H >= 12800`: `XREP-R`'s majorant plus the new terms: `m_B` with `bitlen <= 16 + log2 H`; `4 L m_D <= 4(36 rho H^4 + (R + 1) H^3) * 0.6932 * 14 + 2H`; `16 V L <= 16 H^2`. Every term is `a H^{-e}` or `a H^{-e}(log2 H + d)` with `e >= 1`, except the constant meter term `8.253 x 10^8`, so the majorant is nonincreasing in `H` and `Need <= G(k) := Phi(k, max(12800, (5/4)^k))`. `G(42) = 1.468 x 10^10` is the maximum on `42 <= k <= 400`.
* *Tail* `k > 400`: at `H = (5/4)^k` every non-constant term is `P(k) theta^k` with `deg P <= 2` and `theta <= rho^2/(5/4) = 0.8896`. The new two-block term is the largest, and `(401/400)^2 * 0.8896 < 1`; expanded into monomials `c k^i (log2 H)^j theta^k` (`j <= 1`, power of `H` at most 3, `log2 H <= 0.3219281 k`), together with `XREP-R`'s terms, every monomial has `theta (401/400)^{i+j} <= 0.8941 < 1`. So every non-constant term decreases from `k = 400` on. At `k = 400` their sum is below `2 x 10^-7` (the new two-block term `4.4 x 10^-8`, `XREP-R`'s part `6.2 x 10^-8`, the rest of the meter and `16 V L` together `below 10^-31`). So the majorant is below the meter constant plus `2 x 10^-7` for every `k > 400` [proved; verifier [D]].

`N_blk L <= W_blk` and `W_blk >= H^3` hold on the exact range, and all parameters are nondecreasing in the scale [proved; verifier [D]].

**Theorem RM.** [proved] Both branches of `XREP-RM` satisfy (B1) and (B3): each receives only `n`, `L`, `u` and the reads, and runs in worst-case `O(nL + L)` word-RAM work on every input. For every `L >= 400`, every integer `u >= 3`, and every `n` at which `H_0` is affordable, branch `s` outputs a rotation of `S` with probability at least `1 - 2^-u` for every `S in H_RMs(L)`, and branch `m` does so for every `S in H_RMm(L)`. With Proposition SC-RM, branch `s` is raw-complete on `H_RMs(L)` and branch `m` on `H_RMm(L)`, both with `c_RM = 6 x 10^10` and block failure at most `10 * 2^-12`, and each outputs **one** word. As a family of two branches they are raw-complete on `H_RM(L) ⊇ H_RR(L)`.

*Proof.* Fix one block, `H >= h` and `k >= k_S`. The clauses hold at `k` (Lemma MONO′).

*Events.* These are `XREP-R`'s four events (G_c), (G_T), (G_R), (G_E), each failing with probability at most `2^-11` [imported, audited: periodic-run-counts-506-review.md, PASS with repairs R-PR-1..R-PR-5; they are `XREP′`'s audited events], plus two new ones:

* (G_B): every pattern `B_{j,phi,b}` of the fixed family of `S` (at most `3P <= 3h` patterns, Lemma ST(4) under (R6+)) has its two-block sample mean within `1/(4H)`. This fails with probability at most `2^-12` by Bernstein with `m_B`.
* (G_D): the meter statistic that `S` determines (route A: the first absent letter, `L′ = L`; route D: `b*` and `L′ = p floor(L/p)`) has its meter-sample mean within `f_b/(3h^2)` or `|delta_{b*}|/(3h^2)`. This fails with probability at most `2^-12` by Proposition LM-cost (branch `m` only).

The block fails with probability at most `2^-9 + 2 * 2^-12 = 10 * 2^-12`.

The queries are adaptive. As in `XREP`, the events concern fixed pattern sets, and by the induction below every query lies in them.

*On the events.*

* *Start.* As in `XREP-R`, with Lemma MK′ in place of Lemma MK. The count test returns a `k`-mer of least count `c*`, which is not a phase `k`-mer, and the first reveal returns a true non-run vertex.
* *Exploration* (induction). Non-run true vertices are explored exactly as in `XREP′` (R1, R2, Lemma XR1). A phase window `F_phi` records exactly its breaking arrows of positive count. By Lemma TB with ISO at `k`, `c(B_{phi,b}) = c(F_phi b)`. On (G_B), count at least 1 gives `y^ >= 1/h - 1/(4H) >= 3/(4H) > 1/(2H)`, and count 0 gives `y^ <= 1/(4H)`. So every discovered string is a true window or a phase window, and every arrow out of a discovered vertex is recorded or is a cycle arrow into a discovered phase window. `G_S` is strongly connected, so every vertex is discovered. At most `h + P <= 2h <= V` are discovered (Lemma ST(4) under (R6+)).
* *Counts.* The recorded non-run-tail arrows are all the arrows of `G_S` with non-run tails, with counts in `[1, M]`. Their gcd is 1. If `J = 0` this is Lemma UNIT. If `J >= 1` it is (R5), because each breaking count is `c(H)` minus counts of non-run-tail arrows, and `c(H)` is a sum of non-run-tail counts, so any common divisor of the non-run-tail counts divides every non-cycle count. So Lemma FR returns them exactly (`eps′ h <= 1/50`). By Lemma HF, the breaking counts are exact.
* *Windings.* Lemma FL gives `beta`, `epsilon`, `Delta`, and Lemma GI′ gives `R_j`, `H_nc`, `C` and `D′` exactly. Branch `s`: (R4) and Lemma SC [imported, audited: periodic-run-counts-506-review.md, PASS with repairs R-PR-1..R-PR-5]. Branch `m`, route A: `f_b` is exact (Lemma LM(3)). On (G_D), `round(f_b/z^) = h` (Lemma LM(3)), and then `|w^_j - w_j| <= eps′ h <= 1/50` because `|g^_j - G_j/h| <= p_j eps′` (Lemma GI′(1); `XREP-R` §2). Branch `m`, route D: `delta_{b*}` and `S_{b*}` are exact (Lemma LM(4)), `b*` is the letter `S` determines, (L*) holds for `b*` (the condition is `delta^2/S_b >= L′/h`, which is strongest at the maximiser), and `p <= p_R(L) < h/4`. So on (G_D), `round((h^ - C)/p) = w` (Lemma LM(4)). In every case the recorded multigraph with the cycle arrows is `G_S`.
* *Circuit and amplification* as in `XREP` Theorem XR. The vote fails only if at least `g/2` blocks fail, with probability at most `2^g (10 * 2^-12)^{g/2} = (40/4096)^{g/2} <= 2^{-1.66 u} <= 2^-u`, since `g >= u/2`.

*Work.* `XREP-R`'s accounting with the memo by `k`-mer, so that a block makes at most `(L - k) + V` relay estimates: `L - k` for the first vertex, at most one for each other non-phase vertex, and at most one for each distinct phase `k`-mer, of which there are at most as many as phase windows. This is within the term `(L + V + 1) k m_R` of `W_blk`. Without the memo, a child of a run vertex costs `L - k` relay estimates, and an adversarial input can have `3V` such children (audit R-MD-1, as R-PR-1 for `XREP-R`). If a phase window could pay both as a child and through its class memo, the count could reach `(L - k) + 2V`, outside that term; the rule of §3.2 (a phase window takes its array from the class memo, and each `k`-mer is estimated at most once) excludes this. The reveal passes number at most `V + 1` and the arrows at most `4V`, as in `XREP-R`. Plus: at most `3V` two-block estimates, each one pass of `(2k + 1)` columns over `m_B` reads plus `O((2k + 3)^2)` exact arithmetic; one meter pass of `4L` per read over `m_D` reads; `O(VL)` for the exact sums `delta_b`, `S_b` over at most `4V` non-cycle arrows; and `O(V)` for the head flow. This is `O(W_blk)`, and `g W_blk <= nL` by affordability. Every loop is capped on every input. ∎

**Proposition HI′ (periods up to `L/2`).** [proved by the same proof; constants as above, since `L′ >= (L + 1)/2` is what `m_D` assumes] Both branches with threshold `tau+ = floor((L - 1)/2)` are raw-complete with `c_RM` on the classes defined in the same way at `tau+` with `XREP-R`'s extra clause (R7): every phase `floor(L/2)`-mer of every run class occurs more often than `c*`. Lemma MK′ used `tau <= p_R`, and (R7) replaces it, as in `XREP-R`'s Proposition HI. Route D used `p <= p_R(L) < h/4` for its margin `4p/11`. At `tau+` only `p <= floor((L - 1)/2) < h/2` holds, and Lemma LM(4) then gives `|h^ - h| <= 2p/5 < p/2`, so `round((h^ - C)/p) = w` still holds. Every other step uses only `p <= floor((L - 1)/2)`: `L′ >= (L + 1)/2`, the mirror of ST(2) in Lemma HF, and ST(3).

## 5. The packet's items

* **(i) `N*` and coverage.** [proved] Under the promise, `n >= c_RM c_B h^4 u/L`. The meter uses `m_D` reads, about `369 H^4/L`. The two-block test uses `m_B`, about `1/42` of `m_E` at the worst point.
* **(ii) Which truths.** [proved] `H_RMs(L)` and `H_RMm(L)`, properties of `S` alone. Both are nonempty (§6). `H_RR ⊆ H_RMs`, and `H_XR′ ⊆ H_RMs ∩ H_RMm` (Proposition CONT′).
* **(iii) Time.** [proved] Worst-case `O(nL + L)` for each branch.
* **(iv) Failure.** [proved] At most `10 * 2^-12` per block and `2^-u` overall.
* **(v) List size.** [proved] One word per branch. The family has two branches (equivalently, list size 2). This is a fixed constant, unlike the `(M + 1)^J` list that `XREP-R` rejected.

## 6. Explicit members at `L = 1000` outside every existing row

[numerical: exact computations on five specific words, verifier [F]; outside-row facts proved from them as in `XREP` note §6.1] `Random(seed)` is Python's `random.Random(seed)` drawing uniformly from `ACGT`. In every word, positions count from 0.

| Word | Construction | `h` | `k_S` | classes `(p, long, medium)` | `D′` | `Omega` | branch | why outside `H_RR` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `MED` | 7000 letters of `Random(50641)`; `A^1002` after letter 2000 and `A^600` after letter 5000 | 8602 | 40 | `A`: (1, 1, 1) | 7078 | 0.22 | `s` and `m` (route A) | GAP fails |
| `MED3` | 6000 letters of `Random(50651)`; 1002 letters of `(ACG)^inf` after letter 2000, 600 after letter 4500 | 7602 | 40 | `ACG`: (3, 1, 1) | 6075 | 0.25 | `s` and `m` (route A, `T`) | GAP fails |
| `DOM` | `A^4990 C` + 9 letters of `Random(50643)` | 5000 | 38 | `A`: (1, 1, 0) | 47 | 105.4 | `m` (route A) | (R4) fails |
| `DOM2` | `A^4000` + 30 letters + 1000 letters of `(CG)^inf` + 30 letters (`Random(50652)`) | 5060 | 38 | `A`: (1, 1, 0); `CG`: (2, 1, 0) | 133 | 89.4 | `m` (route A, `T`) | (R4) fails |
| `DOM4` | 4960 letters of `(ACGT)^inf` + 40 letters of `Random(50653)` | 5000 | 38 | `ACGT`: (4, 1, 0) | 75 | 65.7 | `m` (route D) | (R4) fails |

All five are in `C_506(1000)` (compacted BEST count) and in the stated branch's class. All five violate (KRμ), so they lie outside `H_XR′`, `H_XR` and `H_LM`. Each has two coinciding `(L-1)`-windows or `L`-windows, so `dmin <= 1`. None is `a^{h-1} c`, and `2L <= h < K(1000) = 3.38 x 10^14`. As in the `XREP` note §6.1, they therefore lie outside `W_band`, `H_gamma3`, `D1`, `SHORT`, the `R3` and `R4` rows, every band or `h = L` row, and the `LWSEP` and `LMARK` rows [proved from the computed facts and the rows' definitions]. They lie outside `XREP-R`'s class for the stated reason [proved from the computed facts]. `DOM` and `DOM4` have run windows of counts up to 3992 and 991 [numerical].

Oracle runs (every estimate moved to an end of its tolerance, alternating, or random inside it) [numerical; verifier [F], [E]]:

* `MED`: branch `s` (`hi`) and branch `m` (`lo`) return `canon(S)`. With `XREP-R`'s old end pattern the block stops at "flow" (modes `exact`, `hi`, `lo`, `alt`).
* `MED3`: branch `s` (`alt`) and branch `m` (`hi`) return `canon(S)`.
* `DOM`: branch `m` (`hi`, `alt`) returns it; branch `s` (`hi`) returns a wrong word, which is `XREP-R`'s failure.
* `DOM2`: branch `m` (`lo`) returns it.
* `DOM4`: branch `m` (`hi`, `lo`, route D) returns it.

Verifier [E] adds exact-oracle runs on small members (`L in {16, 24, 32}`, below the class's `L >= 400`, so they check the code path only) of 13 shapes. Eight are `XREP-R`'s shapes (members of `H_RR`, the containment). Two are MED analogues: a long and a medium run of `A`, and the same for `AC`. Three are DOM analogues: a homopolymer, two classes with an absent letter, and `ACGT` with route D. Each runs in five modes, at two scales, in each branch whose class contains the word. All 1950 such runs return `canon(S)` [numerical]; the largest rounding distance is 0.024 laps in branch `s` and 0.337 in branch `m` (route D's margin is `4/11`).

## 7. Obstructions

All witnesses below are in `C_506(1000)` [numerical; verifier [G]].

* **Shadowed medium run (ISO fails).** [proved: Lemma TB; witness `SHADOW`] 5000 letters of `Random(50654)` with `A^1002 C A^600` after letter 2000 (`h = 6603`). The medium run starts one letter after the long one, so the `k_S` letters exactly one read before its end are `A`s. `c(B_{0,b}) = 2` while `c(A^999 b) = 1`, and `XREP-RM` returns no word in modes `exact`, `hi`, `lo` and `alt` (in each it stops at "flow"). (R1) also fails there. [judgement] A medium run in step with another stretch of its kind exactly `lambda` letters before its end needs a third block, or the start-side analogue: a two-block test anchored at the run's start.
* **Same outer context (R1 fails).** [numerical; witness `SAMECTX`] `A^1002 C X` and `A^600 C X` with the same 60-letter `X` (`Random(50655)`, `h = 7724`). ISO holds, but the windows that leave the long run (`A^t C X...`) have no short certificate. Every short pattern there also counts the medium run's identical exit, and only the run length, more than `k_S` letters away, tells them apart. [judgement] The natural fix is two-block certificates for non-run windows: a periodic block at the window's far end, like `B_{phi,b}`. Making the exploration find them in `O(1)` estimates per vertex is open.
* **Balanced composition, dominant run.** [proved: Lemma LM(4) with `delta = 0`; witness `BAL`] `(AC)^2475` + 25 `A`s and 25 `C`s shuffled by `Random(50656)` (`h = 5000`, `Omega = 57.1`). `delta_b = 0` for every letter and there is no absent letter, so branch `m` refuses. (R4) fails, and branch `s` returns a wrong word at worst-case estimates. [judgement] Pair statistics (for example the count of `AA`, which `(AC)^inf` never shows) would play the meter's role. Lemma LM extends to contiguous `r`-mers with variance about `(2r - 1) rho^r/L′`, at about 5 times the meter's cost for `r = 2`. Not proved here.
* **Two or more classes, one dominant, every letter used.** [witness `TWO`] `A^4500` + 150 letters + 1200 letters of `(CGT)^inf` + 150 letters (`Random(50657)`, `h = 6000`, `Omega = 47.9`). Branch `m` has no route, and branch `s` misses at worst-case estimates. [judgement] A meter with weights `v` that vanish on every run word's composition (`v_0 p_j + sum_b v_b n_{j,b} = 0`) exists whenever `J <= 3`. Its spatial variance needs `L′` to be a common multiple of the periods, or a bound on how much the periods fluctuate inside a window. This is the next packet.
* **Periods above `L/2`, (R5), `h = L`.** As in `XREP-R` [imported, audited: periodic-run-counts-506-review.md, PASS with repairs R-PR-1..R-PR-5]. `h = L` stays with `ONEDEF0` and sepgen.

## 8. How this changes the map

* **New rows** of the map's §2.1 table (audited):

| Regime of the truth | Listed by (raw-complete, fast) | `c_q` | Source (audit state) |
| --- | --- | --- | --- |
| `h > L`, `L >= 400`, `S in C_506(L)`, run windows (period at most `p_R(L)`) with any count: (R1), (R2) on non-run windows; (R3M) no shadowed medium match; (R4) dominance; (R5); (R6+) | **`XREP-RMs` (new; with `XREP-RMm`, replaces `XREP-R`)** | `6 x 10^10` | **Theorem RM** (this note; audited, PASS with repairs R-MD-1..R-MD-5, [medium-and-dominant-runs-506-review.md](medium-and-dominant-runs-506-review.md)) |
| the same with (R4) replaced by: an absent letter, or one class with an off-share letter at `h >= h*` (L*) | **`XREP-RMm` (new; with `XREP-RMs`, replaces `XREP-R`)** | `6 x 10^10` | **Theorem RM** (this note; audited, as above) |
| the same at threshold `floor((L-1)/2)` with (R7) | `XREP-RMs+`, `XREP-RMm+` (not added) | `6 x 10^10` | Proposition HI′ (this note; audited, as above) |

* **Relation to `XREP-R`.** `H_RR ⊆ H_RMs` and `H_XR′ ⊆ H_RMs ∩ H_RMm` (Proposition CONT′), at the same constant. Both notes are audited, so the two branches `XREP-RMs` and `XREP-RMm` replace `XREP-R` in the family: their classes contain `H_RR` and `H_XR′`. The merged family at `0ceb3ca0` has `k = 44` fast branches (`XREP-R` in place of `XREP′`). With this note it has `44 - 1 + 2 = 45`, inside Proposition LC-K's `k <= 128` (`R(45) = 71.7996 + 6 log2(45/16) = 80.751 <= 80.76`) [proved arithmetic, by the map's formula]. The `+` instances of Proposition HI′ are not added; with both of them the family would have `47` (`R(47) = 81.127`). `c_RM` is far below `SHORT`'s `2^4140`, so `C` is unchanged [proved].
* **What is left of short-period runs** (Proposition RUN's obstruction): shadowed medium runs, medium runs with identical outer context, and dominant runs with balanced composition or with every letter used by some run word; plus `XREP-R`'s (R5) and periods above `L/2`.

## 9. Verifier

[verify_506_medium_and_dominant_runs.py](verify_506_medium_and_dominant_runs.py) (next to this note; standard library, `python3 -I`, runs from `docs/research/` with no side folders) prints `OK: 62 checks passed (8 blocks: A B C D E F G L)` and exits 0 in about 4 minutes; `--quick` runs smaller sweeps; `--mutate` replaces one claim in each block by a false variant, prints `MUTATION: 8/8 blocks caught` and exits 1 (exit 2 if a block misses its mutation). Blocks:

* **[A]** Lemma TB by brute force (all `(phi, b)` pairs; the iff, monotonicity, GAP ⇒ ISO; the old end pattern's excess equals the medium ends).
* **[B]** Lemmas HF, GI′, MK′ on every primitive binary word with `h <= 12` (10,111 word-length-threshold cases) and on 453 planted words with medium stretches. For Lemma HF it checks the content, not only the identity `c(H) = sum_x c(xH)`: the head `F_phi[1, lambda) b` and every other tail `x F_phi[1, lambda)` with `x != P[phi]` have no period at most `tau`, at both thresholds (audit R-MD-5).
* **[C]** Lemma LM: invariance under one more winding, `delta_b = p sum d_s`, the exact variance under the read law (channel moments computed from `K` and `M` directly) against the bound, the absent-letter bound, `h* <= 1` for `p = 1` (Lemma LM(5), which the algorithm does not need, R-MD-4), both rounding margins, route D's margin `2p/5` at `2p < h <= 4p` (Proposition HI′, R-MD-2), the Bernstein-size inequality, and the SC route's error at `DOM`'s numbers.
* **[D]** Proposition SC-RM: exact `Need` on every `(L, j)` with `H < 12800`, with `XREP-R`'s rounding term in `W_blk`, monotonicity, the majorant on `42 <= k <= 400` and against exact values at 10 points, and the tail `k > 400` by the term expansion with its value at `k = 400` (audit R-MD-3).
* **[E]** Exact-oracle runs of both branches on small members of 13 shapes. The oracle keeps relay arrays as the algorithm does (`k`-mer memo, phase windows from the class memo, inheritance otherwise, also from run vertices; the inherited arrays are compared with arrays computed from scratch), and the work counters are checked on every run, members and non-members: fresh relay estimates at most `(L - k) + V`, two-block tests at most `3V`, reveal passes at most `V + 1` (audit R-MD-1, R-MD-5).
* **[F]** `MED`, `MED3`, `DOM`, `DOM2`, `DOM4`: class facts, `C_506`, outside-row facts, oracle runs.
* **[G]** `SHADOW`, `SAMECTX`, `BAL`, `TWO`; `MED` with `XREP-R`'s end pattern; and `DOM` through branch `s`. `SHADOW` and the old-pattern `MED` run in modes `exact`, `hi`, `lo` and `alt` (audit R-MD-5).
* **[L]** Every relative link of this note resolves in the note's own folder, and the merged `periodic-run-counts-506.md`, its review, this note's review and its audit checker are linked.

Not checked: the imported results (`XREP′`'s events and constants as audited; `XREP-R`'s Lemmas ST, FL, SC and its Proposition SC′′, audited, PASS with repairs R-PR-1..R-PR-5; Lemma S; Bernstein's inequality; `X5`; the map's rows), and a full block at the theorem's sample sizes.

## Audit

Independent audit: [medium-and-dominant-runs-506-review.md](medium-and-dominant-runs-506-review.md), verdict **PASS with repairs R-MD-1 (moderate) and R-MD-2..R-MD-5 (low)**. The mathematics is correct: Lemmas TB, HF, GI′, MK′, LM, MONO′ and Propositions LM-cost, CONT′, DOM-COV, HI′, SC-RM hold; Theorem RM holds for correctness, failure probability (block `10 * 2^-12`, vote `2^-u`) and the read constant (`c_RM = 6 x 10^10`, exact maximum `5.775005 x 10^10` at `(404, 1, 30)`); the worst-case time claim (B3) needed the relay memo keyed by `k`-mer (R-MD-1). Audit checker [verify_506_medium_and_dominant_runs_audit.py](verify_506_medium_and_dominant_runs_audit.py) (blocks [U1]–[U7]). The review was written against `100b4e43`, with `periodic-run-counts-506.md` and its audit read from a working copy; both are merged at `0ceb3ca0`, against which this note was re-read. All repairs are applied above:

* **R-MD-1 (moderate; time).** §3.2 takes `XREP-R` in its audited form: relay estimates are memoised by `k`-mer, each computed at most once per block; a phase window takes its relay array from its class's distinct phase `k`-mers, also when it is first discovered as a child, which is `XREP-R`'s merged rule that a discovered run window takes no inherited array; every other discovered vertex, also a child of a run vertex, inherits `(a_F[1..], relay mean of its last k-mer)`. Step (d) gives the array of a breaking arrow's head. The *Work* paragraph of Theorem RM states the counts: at most `(L - k) + V` relay estimates, within the term `(L + V + 1) k m_R` of `W_blk`; at most `3V` two-block tests and `V + 1` reveal passes. Without the memo a child of a run vertex costs `L - k` relay estimates and an adversarial input has up to `3V` of them; if a phase window paid both as a child and through its class memo, the count could reach `(L - k) + 2V`, and with the term `(L + 2V + 1) k m_R` the exact `Need` at `(404, 1, 30)` would be `7.319 x 10^10 > c_RM` (audit [U4]). Correctness, the events and the read constant are unchanged.
* **R-MD-2 (low; Proposition HI′).** Lemma LM(4) and its proof add the margin at `p < h/2`: `|u| <= p/(3h) < 1/6` and `|h^ - h| <= 2p/5 < p/2`. Proposition HI′ says that route D used `p < h/4` for `4p/11`, and that at `tau+` the margin `2p/5` keeps `round((h^ - C)/p) = w`.
* **R-MD-3 (low; constants and provenance).** `W_blk(XREP-R)` includes the rounding term `16 M (k + 2)^2 (4V + 1)` (R-PR-2). The exact maximum is `5.77500 x 10^10` (relative change `9.5 x 10^-9`), `1.0819` times `XREP-R`'s `5.33806 x 10^10`. The tail `k > 400` is proved by the term expansion (largest `theta (401/400)^{i+j}` is `0.8941`; at `k = 400` the non-constant terms sum to `1.06 x 10^-7 < 2 x 10^-7`: two-block `4.4 x 10^-8`, `XREP-R`'s part `6.2 x 10^-8`). Every "[imported, unaudited]" label is replaced by "[imported, audited: periodic-run-counts-506-review.md, PASS with repairs R-PR-1..R-PR-5]", the note is linked instead of cited by name, §8's source column records the audit, and verifier [L] checks the links.
* **R-MD-4 (low; routes).** Proposition DOM-COV credits route A for a homopolymer class (route D is never reached; Lemma LM(5) stays as a fact). Step (f) says that branch `m` does not apply `XREP-R`'s test "⊥ unless `D′ > 0` and `Z^ > 0`" (on members `D′ >= 1` by Lemma MK′), and route A stops if `z^ <= 0`.
* **R-MD-5 (low; verifier).** [B] tests that the head and every other tail of a breaking arrow are non-run windows, at both thresholds (32,103 triples). [E] keeps relay arrays as the algorithm does (`k`-mer memo, phase windows from the class memo, inheritance otherwise, compared with arrays from scratch) and checks the work counters on all 2,280 runs, members and non-members (children of run vertices inherit in 2,100 of them). [F] checks the same counters on the `L = 1000` members. [D] includes the rounding term and proves the tail by the term expansion. [G] runs `SHADOW` and the old-pattern `MED` in modes `exact`, `hi`, `lo` and `alt` (each stops at "flow"). [C] marks its `p = 1` check as Lemma LM(5), which the algorithm does not need, and adds route D's margin at `2p < h <= 4p` (worst `0.3999 p`). [L] resolves links in the note's own folder. §9 lists these. The verifier prints `OK: 62 checks passed (8 blocks: A B C D E F G L)` (was 60), and `--mutate` is caught by all 8 blocks.

Family count (§8): the two branches `XREP-RMs` and `XREP-RMm` replace `XREP-R` in the family (their classes contain `H_RR` and `H_XR′`), so the fast family has `44 - 1 + 2 = 45` branches, `R(45) <= 80.76`. The `+` instances of Proposition HI′ are not added. The unaudited note counted at most `48`, with `XREP-RMm` and both `+` instances as additions.

Audit checker: no change. It reads no text of this note, and its checks already test the repaired claims: [U4] uses `W_blk` with the rounding term and tests the `(L + 2V + 1)` sensitivity of R-MD-1, [U3] tests the margin `2p/5` at `p < h/2` of R-MD-2, and [U5] counts the work of the `k`-mer memo against `(L - k) + V`, `3V` and `V + 1`. It prints `OK: 41 checks passed (7 blocks: U1 U2 U3 U4 U5 U6 U7)` as in the review, and `--mutate` is caught by all 7 blocks.

## Ledger

**Question.** `periodic-run-counts-506.md` leaves two items open. (1) **MED**: with several stretches of one period word, some long and some medium, design an exact correction for the short-pattern counts. Test the coordinator's two-block idea, with costs. (2) **DOM**: for genomes that are almost one run, measure the length with placement-average letter statistics (in the style of Lemma V), derive the precision and the read cost against `c N*`, give the class and the theorem, and say where it fails. (3) Combine both into `XREP-RM` with its class, constants, failure probability and `O(nL)` time, and show that it contains `H_RR`. (4) Give members outside every row, and the remaining obstructions.

**Result.**

1. **Lemma TB**: `c(B_{phi,b}) = c(F_phi b) + #(shadowed medium matches)`. It is exact iff ISO, and ISO is monotone and implied by GAP. **Lemma HF**: breaking counts by flow at the head. So the correction needs one two-block **existence** test per breaking arrow, at precision `1/(4H)`, and no subtraction of large counts. **Lemmas MK′, GI′** remove GAP from `XREP-R`'s start and winding steps.
2. **Lemma LM** (length meter): route A, an absent letter (any `J`, no condition); route D, one class with `delta_b = p f_b - n_b h != 0` and `h >= h*_b`, which holds at every `h` for homopolymers. The precision is `1/(3h^2)` relative to the count, and the read cost is `m_D` of about `18 rho h^4/L′`, inside `c N*` with a contribution of `8.25 x 10^8` to the constant.
3. **Theorem RM**: two branches, raw-complete in worst-case `O(nL)` on `H_RMs ⊇ H_RR` and `H_RMm`, with `c_RM = 6 x 10^10` (exact maximum `5.775 x 10^10`), block failure `10 * 2^-12`, overall failure `2^-u`, and one word each. Proposition HI′ carries them to periods up to `L/2` under (R7).
4. Members `MED`, `MED3`, `DOM`, `DOM2`, `DOM4` at `L = 1000`, outside every existing row and outside `H_RR`.
5. Obstructions: `SHADOW` (ISO), `SAMECTX` ((R1) at long-run exits), `BAL` (`delta = 0`), `TWO` (`J >= 2`, no absent letter), all in `C_506`.

**Epistemic class.**

* [proved]: Lemmas TB, HF, GI′, MK′, LM; Propositions LM-cost, DOM-COV, CONT′, SC-RM (exact range, majorant region, the tail by the term expansion); Lemma MONO′; Theorem RM; Proposition HI′ (by the same proof); the outside-row statements from the computed facts.
* [proved, imported, audited]: `XREP′` (Theorem XR′, Lemmas XR1, FR, UNIT, Corollary B1), Lemma S, `X5`, the map's family-size formula.
* [proved, imported, audited (PASS with repairs R-PR-1..R-PR-5)]: `periodic-run-counts-506.md` Lemmas ST, FL, SC, Proposition CONT, the `XREP-R` parameters and Proposition SC′′ (with the rounding term and the per-class memo), and the events of Theorem RR.
* [numerical]: the brute-force counts; every fact about the nine `L = 1000` words; the oracle runs and their work counters.
* [judgement]: the plain descriptions; the fixes proposed in §7; "rare" in Proposition DOM-COV; the reason given for why the meter fits the yardstick.

Independently audited: PASS with repairs R-MD-1..R-MD-5, all applied (Audit section). Not Lean-checked.

**Evidence.** The proofs above; the verifier (`OK`, 8 blocks; `--mutate` fails all 8); the audit of this note [medium-and-dominant-runs-506-review.md](medium-and-dominant-runs-506-review.md) and its checker [verify_506_medium_and_dominant_runs_audit.py](verify_506_medium_and_dominant_runs_audit.py); [periodic-run-counts-506.md](periodic-run-counts-506.md), its verifier and its audit [periodic-run-counts-506-review.md](periodic-run-counts-506-review.md); the `XREP` note and its audit; [almost-constant-proposer-506.md](almost-constant-proposer-506.md) (Lemma S, Lemma V, `ONEDEF0`); [composition3-promise-506.md](composition3-promise-506.md) (`X5`); [list-completeness-map-506.md](list-completeness-map-506.md).

**Failed approaches.**

* *The coordinator's per-offset subtraction.* Count each medium stretch of exact length `r` by a two-block pattern at offset `r` (all `r <= L - 2`), and subtract the sum from `N_phi` or from the end pattern. Each end boundary needs about `3(L - k)` patterns of `2k + 2` points, and there can be up to `3P ~ h` boundaries. Summed to precision `eps′`, the work per block is of order `h L k rho^{2k} H^2`, which exceeds the budget `h^4/L` by a factor growing like `rho^{2k} k` (`~ H^{0.48}` at `H = 2L`) [proved arithmetic for the stated count of patterns; judgement that no cheaper grouping rescues it]. It is not needed: existence comes from one pattern (Lemma TB), and counts come from flow (Lemma HF).
* *Two-block counts at precision `eps′`* (feeding them into Lemma FR). Correct, but `(50/4)^2 = 156` times more two-block reads than the existence test needs.
* *Repairing a false head by balance.* A spurious breaking arrow leads to a path of false vertices that merges into a true vertex. The imbalance shows that something is wrong, but not which in-arrow is false.
* *One statistic for both DOM and non-DOM.* Deciding between the self-consistent solve and the meter inside one proposer needs an estimate of `h`. Near either branch's boundary the estimate is unreliable, and members are lost. Two branches avoid this decision.
* *The plain letter count with `L′ = L` for `p >= 2`.* Windows inside the run then fluctuate by up to `p/L` in composition, which puts a term of order `(p/L)^2` into the variance and a factor `L` into the read cost for large `p`. `L′ = p floor(L/p)` removes it.

**Recommended next packet.**

1. An independent audit of `periodic-run-counts-506.md` and of this note together, especially: Lemma TB's frame argument at wrap-around, the (R5)-to-non-run-tails reduction, Lemma LM(2)–(4), the route-D choice of `b*` as a function of `S`, and Proposition SC-RM's new majorant terms. [Done: both audited; this note PASS with repairs R-MD-1..R-MD-5, review. `XREP-RMs` and `XREP-RMm` replace `XREP-R` in the family (§8). Open: whether the `+` instances are added.]
2. **`J >= 2` meters** (witness `TWO`): weights `v` with `v_0 p_j + sum_b v_b n_{j,b} = 0` for all `j`. Bound the spatial variance with `L′` a multiple of the dominant period, and state the class.
3. **Pair meters** (witness `BAL`): Lemma LM for contiguous 2-mers, with constants.
4. **Two-block certificates for non-run windows** (witness `SAMECTX`), and a start-anchored two-block test for shadowed medium runs (witness `SHADOW`).
