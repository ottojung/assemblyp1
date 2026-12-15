import AssemblyP1.Noisy5BLGuardQ5

/-!
# Closing the accept side of `Psi_U'` at `h = L`: the exact `2^-u`
completeness, the `(S)`-conditional small-`L` assembly, and the status of
runtime and `(GUARD)` (#506 milestone 3, exactly `epsilon = 1/20`)

This module continues `AssemblyP1/Noisy5BLGuardQ5.lean`.  At `h = L`:

1. *Sharper `(Q)` tail.*  The binomial tail of the `(Q)` chain is improved
   from `2^-(u+2)` to `2^-(u+4)` (`binom_tail_le_four`, `Qconj_tail_four`,
   `Qconj_accept_four`).  This is the source note's `(Q)` allocation
   (`1/16` in units of `2^-u`) rather than the weaker `1/4`.
2. *Exact completeness for large `L`.*  With the sharper `(Q)` tail,
   `PsiUc_accept_large_rotate_noQ_le` proves
   `1 - 2^-u <= Pr[Psi_U' accepts]` for `L >= 18` -- the completeness
   constant of `(GUARD)` -- with no `(Q)`-type hypothesis left.
3. *The `(S)` conjunct at `L <= 17`.*  The concrete small-`L` test of the
   long-guard note is guard3's `Psi_{L-1}` at exponent `u+34`; it is not
   formalized in Lean (see `docs/research/lean-506-guard-random.md`).  The
   exact assembly lemma `otherConj_accept_small` and its decision form
   `PsiUc_accept_small_rotate` therefore take its completeness as the
   explicit hypothesis `hS : 1 - 2^-(u+34) <= Pr[Sconj]` at the same read
   law `noisy5Law` and the same constant.  `small_threshold_le` shows that
   the `n`-threshold `10^6 L (u+34+ln L)` of that test is implied by the
   `2^29 L (u+ln L)` threshold used here.
4. *One accept theorem for every `L >= 2`.*  `PsiUc_accept_rotate_le`
   combines items 2 and 3: `1 - 2^-u <= Pr[Psi_U' accepts]`, with `(S)`
   needed only on the small-`L` branch.

Exactly `epsilon = 1/20`; no other noise rate is considered.  No `sorry`,
`admit` or `axiom` is used.

The packet item "discharge the remaining `Sconj`-type hypothesis of
`PsiUc_accept_large_rotate_noQ`" does not apply as written: that theorem has
no hypothesis on `Sconj` (it is a free parameter) and its `18 <= L` makes the
conjunct `(L <= 17 -> Sconj r)` vacuous.  `otherConj_congr_of_large` records
this exactly (the `otherConj` event is independent of `Sconj` for `L >= 18`).
-/

namespace AssemblyP1.Noisy5BLGuardQ6

open Finset
open scoped BigOperators Classical
open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.Noisy5BLGuardRandom
open AssemblyP1.Noisy5BLGuardRandomRepair
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardConc
open AssemblyP1.Noisy5BLGuardLag
open AssemblyP1.Noisy5BLGuardQ2
open AssemblyP1.Noisy5BLGuardQ3
open AssemblyP1.Noisy5BLGuardQ4
open AssemblyP1.Noisy5BLGuardQ5
open AssemblyP1.NoisyReadModel
open AssemblyP1.Noisy5AdjacentLower
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.FiniteReadRecovery

noncomputable section

/-! ## 1. The sharper `(Q)` tail -/

/-- **The `(Q)` binomial tail at `2^-(u+4)`**: `C(G_Q, G_Q/2+1) q^(G_Q/2+1) <=
2^-(u+4)` with `q = G_Q/(49(u+2))`, for every `u >= 3`.  Same proof as
`binom_tail_le`, with the two extra exponent bits carried through the
induction (`2^50 <= 5^22 <= (245/43)^22` at `u = 3`). -/
theorem binom_tail_le_four (u : ℕ) (hu : 3 ≤ u) :
    (Nat.choose (GQ u) (GQ u / 2 + 1) : ℝ) *
        ((GQ u : ℝ) / (49 * ((u : ℝ) + 2))) ^ (GQ u / 2 + 1) ≤
      (1 / 2 : ℝ) ^ (u + 4) := by
  have hG : GQ u = 6 * u + 25 := rfl
  have hk : GQ u / 2 + 1 = 3 * u + 13 := by unfold GQ; omega
  have hGcast : (GQ u : ℝ) = 6 * (u : ℝ) + 25 := by unfold GQ; push_cast; ring
  have hq0 : 0 ≤ (GQ u : ℝ) / (49 * ((u : ℝ) + 2)) := by positivity
  have hq_le : (GQ u : ℝ) / (49 * ((u : ℝ) + 2)) ≤ 43 / 245 := by
    rw [hGcast, div_le_iff₀ (by positivity)]
    have hu3 : (3 : ℝ) ≤ u := by exact_mod_cast hu
    nlinarith
  have hchoose : (Nat.choose (GQ u) (GQ u / 2 + 1) : ℝ) ≤ (2 : ℝ) ^ (GQ u) := by
    exact_mod_cast Nat.choose_le_two_pow (GQ u) (GQ u / 2 + 1)
  have hpow : ((GQ u : ℝ) / (49 * ((u : ℝ) + 2))) ^ (GQ u / 2 + 1) ≤
      (43 / 245 : ℝ) ^ (GQ u / 2 + 1) :=
    pow_le_pow_left₀ hq0 hq_le _
  refine (mul_le_mul hchoose hpow (by positivity) (by positivity)).trans ?_
  rw [hk, hG]
  have hstep : (2 : ℝ) ^ 7 ≤ (245 / 43 : ℝ) ^ 3 := by norm_num
  have hmain : ∀ d : ℕ,
      (2 : ℝ) ^ (7 * (3 + d) + 29) ≤ (245 / 43 : ℝ) ^ (3 * (3 + d) + 13) := by
    intro d
    induction d with
    | zero =>
        have h52 : (2 : ℝ) ^ 50 ≤ (5 : ℝ) ^ 22 := by norm_num
        have h5 : (5 : ℝ) ≤ 245 / 43 := by norm_num
        calc (2 : ℝ) ^ 50 ≤ (5 : ℝ) ^ 22 := h52
          _ ≤ (245 / 43 : ℝ) ^ 22 := pow_le_pow_left₀ (by norm_num) h5 22
    | succ d ih =>
        have e1 : 7 * (3 + (d + 1)) + 29 = (7 * (3 + d) + 29) + 7 := by ring
        have e2 : 3 * (3 + (d + 1)) + 13 = (3 * (3 + d) + 13) + 3 := by ring
        rw [e1, e2,
          show (2 : ℝ) ^ ((7 * (3 + d) + 29) + 7) =
            2 ^ (7 * (3 + d) + 29) * 2 ^ 7 from pow_add _ _ _,
          show (245 / 43 : ℝ) ^ ((3 * (3 + d) + 13) + 3) =
            (245 / 43) ^ (3 * (3 + d) + 13) * (245 / 43) ^ 3 from pow_add _ _ _]
        calc (2 : ℝ) ^ (7 * (3 + d) + 29) * 2 ^ 7
            ≤ (245 / 43 : ℝ) ^ (3 * (3 + d) + 13) * 2 ^ 7 :=
              mul_le_mul_of_nonneg_right ih (by positivity)
          _ ≤ (245 / 43 : ℝ) ^ (3 * (3 + d) + 13) * (245 / 43) ^ 3 :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
  have hd : (2 : ℝ) ^ (7 * u + 29) ≤ (245 / 43 : ℝ) ^ (3 * u + 13) := by
    obtain ⟨d, rfl⟩ : ∃ d, u = 3 + d := ⟨u - 3, by omega⟩
    exact hmain d
  have hinv : (43 / 245 : ℝ) ^ (3 * u + 13) ≤ 1 / 2 ^ (7 * u + 29) := by
    rw [show (43 / 245 : ℝ) = (245 / 43)⁻¹ by norm_num, inv_pow, one_div]
    exact inv_anti₀ (by positivity) hd
  calc (2 : ℝ) ^ (6 * u + 25) * (43 / 245) ^ (3 * u + 13)
      ≤ (2 : ℝ) ^ (6 * u + 25) * (1 / 2 ^ (7 * u + 29)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (1 / 2 : ℝ) ^ (u + 4) := by
        rw [show 7 * u + 29 = 6 * u + 25 + (u + 4) by ring, pow_add]
        rw [show (1 / 2 : ℝ) ^ (u + 4) = 1 / 2 ^ (u + 4) by rw [div_pow, one_pow]]
        field_simp
        rw [← pow_add, ← pow_add]

/-- **`Qconj_tail` at `2^-(u+4)`.** -/
theorem Qconj_tail_four {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hu : 3 ≤ u) (hG : GQ u ≤ n) :
    eventProb (noisy5Law S L) n (fun r => ¬ Qconj u r) ≤ (1 / 2 : ℝ) ^ (u + 4) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hmono : eventProb (noisy5Law S L) n (fun r => ¬ Qconj u r) ≤
      eventProb (noisy5Law S L) n (fun r =>
        GQ u / 2 + 1 ≤ (Finset.univ.filter (fun j : Fin (GQ u) => qBad S u r j)).card) :=
    eventProb_mono _ (fun w => hp.1 w) n (fun r h => card_qBad_of_not_Qconj S h)
  exact hmono.trans ((eventProb_card_qBad_le S hSL hu hG).trans (binom_tail_le_four u hu))

/-- **`Qconj` accept form at `2^-(u+4)`.** -/
theorem Qconj_accept_four {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hu : 3 ≤ u) (hG : GQ u ≤ n) :
    1 - (1 / 2 : ℝ) ^ (u + 4) ≤
      eventProb (noisy5Law S L) n (fun r => Qconj u r) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have h := eventProb_compl (noisy5Law S L) hp n (fun r => Qconj u r)
  have ht := Qconj_tail_four S hSL hu hG
  linarith

/-! ## 2. Exact completeness for `L >= 18` -/

/-- **`otherConj_accept_large` at the source allocation** (the `(Q)` term is
`2^-(u+4)`). -/
theorem otherConj_accept_large_four {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 18 ≤ L) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth28 : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2 + Real.log (L : ℝ)) ≤ (n : ℝ))
    (hnth29 : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (hg : ∀ a, readCount g a = genomeCount S a)
    (hlag : ∀ (s : Fin (L - 1)) (a b : DNA),
      lagRead (by omega : 0 < L) g (s.val + 1) b a = lagGenome S (L - (s.val + 1)) a b)
    (hQ : 1 - (1 / 2 : ℝ) ^ (u + 4) ≤ eventProb (noisy5Law S L) n
      (fun r => Qconj u r)) :
    1 - ((1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 3) +
        (1 / 2 : ℝ) ^ (u + 4)) ≤
      eventProb (noisy5Law S L) n
        (fun r => Vconj (u + 2) g r ∧ UMconj u g r ∧
          BNDconj u (by omega : 0 < L) g r ∧ Qconj u r) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  have hV := Vconj_tail S hSL hL2 hn hu hnth28 g hg
  have hV' : 1 - (1 / 2 : ℝ) ^ (u + 2) ≤
      eventProb (noisy5Law S L) n (fun r => Vconj (u + 2) g r) := by
    have h := AssemblyP1.Noisy5BLGuardRandomRepair.eventProb_compl (noisy5Law S L) hp n
      (fun r => ¬ Vconj (u + 2) g r)
    simp only [not_not] at h
    linarith
  have hUM := UMconj_tail S hSL hL2 hn hu hnth29 g hg
  have hUM' : 1 - (1 / 2 : ℝ) ^ (u + 2) ≤
      eventProb (noisy5Law S L) n (fun r => UMconj u g r) := by
    have h := AssemblyP1.Noisy5BLGuardRandomRepair.eventProb_compl (noisy5Law S L) hp n
      (fun r => ¬ UMconj u g r)
    simp only [not_not] at h
    linarith
  have hBND := BNDconj_tail S hL0 hL2 hn hu hnth29 g hlag
  have hBND' : 1 - (1 / 2 : ℝ) ^ (u + 3) ≤
      eventProb (noisy5Law S L) n (fun r => BNDconj u hL0 g r) := by
    have h := AssemblyP1.Noisy5BLGuardRandomRepair.eventProb_compl (noisy5Law S L) hp n
      (fun r => ¬ BNDconj u hL0 g r)
    simp only [not_not] at h
    linarith
  exact eventProb_four_and_ge (noisy5Law S L) hp n _ _ _ _ _ _ _ _ _ hV' hUM' hBND' hQ

/-- **The accept side of `(GUARD)` at `h = L`, `L >= 18`, at the exact
`2^-u` completeness**: no `(Q)`-type hypothesis remains. -/
theorem PsiUc_accept_large_rotate_noQ_le {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 18 ≤ L) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth28 : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2 + Real.log (L : ℝ)) ≤ (n : ℝ))
    (hnth29 : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (hgate : gate L u n = true) (hprim : primitiveOk g = true) :
    1 - (1 / 2 : ℝ) ^ u ≤
      eventProb (noisy5Law S L) n (fun r => PsiUc u (by omega : 0 < L) Sconj g r = true) := by
  have hGn : GQ u ≤ n := GQ_le_of_gate (by omega) hgate
  have hQ : 1 - (1 / 2 : ℝ) ^ (u + 4) ≤
      eventProb (noisy5Law S L) n (fun r => Qconj u r) :=
    Qconj_accept_four S hSL hu hGn
  have hmain := PsiUc_accept_large_rotate S hSL hL hn hu hnth28 hnth29 g d hg
    ((1 / 2 : ℝ) ^ (u + 4)) hQ Sconj hgate hprim
  have hp2 : (1 / 2 : ℝ) ^ (u + 2) = (1 / 2 : ℝ) ^ u * (1 / 4) := by
    rw [pow_add]; norm_num
  have hp3 : (1 / 2 : ℝ) ^ (u + 3) = (1 / 2 : ℝ) ^ u * (1 / 8) := by
    rw [pow_add]; norm_num
  have hp4 : (1 / 2 : ℝ) ^ (u + 4) = (1 / 2 : ℝ) ^ u * (1 / 16) := by
    rw [pow_add]; norm_num
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ u := pow_pos (by norm_num) u
  have hT : (((1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 3) +
        (1 / 2 : ℝ) ^ (u + 4)) + (1 / 2 : ℝ) ^ (u + 2)) ≤ (1 / 2 : ℝ) ^ u := by
    rw [hp2, hp3, hp4]
    nlinarith
  linarith

/-! ## 3. The `(S)`-conditional assembly for `L <= 17` -/

/-- The `(S)` sample threshold of the long-guard note,
`10^6 L (u+34+ln L)`, is implied by the `2^29 L (u+ln L)` threshold used by
the assembled guard (`u >= 3`, `L >= 1`). -/
theorem small_threshold_le {L u : ℕ} (hL : 1 ≤ L) (hu : 3 ≤ u) :
    (10 : ℝ) ^ 6 * (L : ℝ) * ((u : ℝ) + 34 + Real.log (L : ℝ)) ≤
      (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
  have hu' : (3 : ℝ) ≤ u := by exact_mod_cast hu
  have hx : 0 ≤ (u : ℝ) + Real.log (L : ℝ) := by positivity
  have hA : (u : ℝ) + 34 + Real.log (L : ℝ) ≤ 14 * ((u : ℝ) + Real.log (L : ℝ)) := by
    nlinarith
  calc (10 : ℝ) ^ 6 * (L : ℝ) * ((u : ℝ) + 34 + Real.log (L : ℝ))
      ≤ (10 : ℝ) ^ 6 * (L : ℝ) * (14 * ((u : ℝ) + Real.log (L : ℝ))) := by
        apply mul_le_mul_of_nonneg_left hA
        positivity
    _ = ((10 : ℝ) ^ 6 * 14) * ((L : ℝ) * ((u : ℝ) + Real.log (L : ℝ))) := by ring
    _ ≤ (2 : ℝ) ^ 29 * ((L : ℝ) * ((u : ℝ) + Real.log (L : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hL0.le hx)
        norm_num
    _ = (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) := by ring

/-- **The non-`U'` accept bound at `L <= 17`**, from `(V)`, `(S)`, `(UM)`
and `(BND)` at the source allocation.  `hS` is the completeness of the
imported small-`L` test `Psi_{L-1}` at `u+34` (not formalized in Lean). -/
theorem otherConj_accept_small {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 2 ≤ L) (hL17 : L ≤ 17) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth28 : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2 + Real.log (L : ℝ)) ≤ (n : ℝ))
    (hnth29 : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (hS : 1 - (1 / 2 : ℝ) ^ (u + 34) ≤ eventProb (noisy5Law S L) n Sconj) :
    1 - ((1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 34) + (1 / 2 : ℝ) ^ (u + 2) +
        (1 / 2 : ℝ) ^ (u + 3)) ≤
      eventProb (noisy5Law S L) n (fun r => otherConj u (by omega : 0 < L) Sconj g r) := by
  classical
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hL0 : 0 < L := by omega
  have hV := Vconj_tail S hSL hL hn hu hnth28 g (readCount_rotate S hSL g d hg)
  have hV' : 1 - (1 / 2 : ℝ) ^ (u + 2) ≤
      eventProb (noisy5Law S L) n (fun r => Vconj (u + 2) g r) := by
    have h := AssemblyP1.Noisy5BLGuardRandomRepair.eventProb_compl (noisy5Law S L) hp n
      (fun r => ¬ Vconj (u + 2) g r)
    simp only [not_not] at h
    linarith
  have hUM := UMconj_tail S hSL hL hn hu hnth29 g (readCount_rotate S hSL g d hg)
  have hUM' : 1 - (1 / 2 : ℝ) ^ (u + 2) ≤
      eventProb (noisy5Law S L) n (fun r => UMconj u g r) := by
    have h := AssemblyP1.Noisy5BLGuardRandomRepair.eventProb_compl (noisy5Law S L) hp n
      (fun r => ¬ UMconj u g r)
    simp only [not_not] at h
    linarith
  have hBND := BNDconj_tail_rotate S hSL hL0 hL hn hu hnth29 g d hg
  have hBND' : 1 - (1 / 2 : ℝ) ^ (u + 3) ≤
      eventProb (noisy5Law S L) n (fun r => BNDconj u hL0 g r) := by
    have h := AssemblyP1.Noisy5BLGuardRandomRepair.eventProb_compl (noisy5Law S L) hp n
      (fun r => ¬ BNDconj u hL0 g r)
    simp only [not_not] at h
    linarith
  have hfour := eventProb_four_and_ge (noisy5Law S L) hp n
    (fun r => Vconj (u + 2) g r) Sconj (fun r => UMconj u g r)
    (fun r => BNDconj u hL0 g r) (fun r => Classical.propDecidable _) _ _ _ _
    hV' hS hUM' hBND'
  have hmono : @eventProb _ _ (noisy5Law S L) n
      (fun r => Vconj (u + 2) g r ∧ Sconj r ∧ UMconj u g r ∧ BNDconj u hL0 g r)
      (fun r => Classical.propDecidable _) ≤
      eventProb (noisy5Law S L) n (fun r => otherConj u hL0 Sconj g r) := by
    exact @AssemblyP1.Noisy5BLGuardQ5.eventProb_mono _ _ (noisy5Law S L)
      (fun w => hp.1 w) n _ _ (fun r => Classical.propDecidable _) _
      (fun r hr => by
        obtain ⟨h1, h2, h3, h4⟩ := hr
        unfold otherConj
        exact ⟨h1, fun _ => h2, fun h18 => absurd h18 (by omega)⟩)
  exact hfour.trans hmono

/-- **The assembled accept bound at `L <= 17`**, from the `(S)` completeness
hypothesis.  The conclusion is `1 - (7/8 * 2^-u + 2^-(u+34)) - 2^-(u+2)`,
i.e. the source allocation `(V) 1/4 + (S) 2^-34 + (UM) 1/4 + (BND) 1/8`
plus `(U') 1/4` in units of `2^-u`. -/
theorem PsiUc_accept_small_rotate {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 2 ≤ L) (hL17 : L ≤ 17) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth28 : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2 + Real.log (L : ℝ)) ≤ (n : ℝ))
    (hnth29 : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (hgate : gate L u n = true) (hprim : primitiveOk g = true)
    (hS : 1 - (1 / 2 : ℝ) ^ (u + 34) ≤ eventProb (noisy5Law S L) n Sconj) :
    1 - (((1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 34) + (1 / 2 : ℝ) ^ (u + 2) +
        (1 / 2 : ℝ) ^ (u + 3)) + (1 / 2 : ℝ) ^ (u + 2)) ≤
      eventProb (noisy5Law S L) n
        (fun r => PsiUc u (by omega : 0 < L) Sconj g r = true) := by
  have hL0 : 0 < L := by omega
  have hOther := otherConj_accept_small S hSL hL hL17 hn hu hnth28 hnth29 g d hg
    Sconj hS
  have hFull : 1 - ((1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 34) +
        (1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 3)) ≤
      eventProb (noisy5Law S L) n (OtherFull u hL0 Sconj g) := by
    rw [eventProb_OtherFull_eq u hL0 Sconj g S hgate hprim]
    exact hOther
  exact PsiUc_accept_strong hL0 Sconj g S hSL hL hn hu hnth29
    ((1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 34) + (1 / 2 : ℝ) ^ (u + 2) +
      (1 / 2 : ℝ) ^ (u + 3)) hFull

/-- The small-`L` accept bound in the clean `2^-u` form. -/
theorem PsiUc_accept_small_rotate_le {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 2 ≤ L) (hL17 : L ≤ 17) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth28 : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2 + Real.log (L : ℝ)) ≤ (n : ℝ))
    (hnth29 : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (hgate : gate L u n = true) (hprim : primitiveOk g = true)
    (hS : 1 - (1 / 2 : ℝ) ^ (u + 34) ≤ eventProb (noisy5Law S L) n Sconj) :
    1 - (1 / 2 : ℝ) ^ u ≤
      eventProb (noisy5Law S L) n
        (fun r => PsiUc u (by omega : 0 < L) Sconj g r = true) := by
  have hmain := PsiUc_accept_small_rotate S hSL hL hL17 hn hu hnth28 hnth29 g d hg
    Sconj hgate hprim hS
  have hp2 : (1 / 2 : ℝ) ^ (u + 2) = (1 / 2 : ℝ) ^ u * (1 / 4) := by
    rw [pow_add]; norm_num
  have hp3 : (1 / 2 : ℝ) ^ (u + 3) = (1 / 2 : ℝ) ^ u * (1 / 8) := by
    rw [pow_add]; norm_num
  have h34 : (1 / 2 : ℝ) ^ (u + 34) ≤ (1 / 2 : ℝ) ^ (u + 3) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ u := pow_pos (by norm_num) u
  have hT : (((1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 34) + (1 / 2 : ℝ) ^ (u + 2) +
        (1 / 2 : ℝ) ^ (u + 3)) + (1 / 2 : ℝ) ^ (u + 2)) ≤ (1 / 2 : ℝ) ^ u := by
    rw [hp2, hp3]
    nlinarith
  linarith

/-! ## 4. One accept theorem for every `L >= 2` -/

/-- **The accept side of `(GUARD)` at `h = L` for every `L >= 2`** at
`C_G = 2^29` and the exact `2^-u` completeness, with the `(S)` input needed
only when `L <= 17`. -/
theorem PsiUc_accept_rotate_le {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 2 ≤ L) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth28 : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2 + Real.log (L : ℝ)) ≤ (n : ℝ))
    (hnth29 : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (hgate : gate L u n = true) (hprim : primitiveOk g = true)
    (hS : L ≤ 17 → 1 - (1 / 2 : ℝ) ^ (u + 34) ≤ eventProb (noisy5Law S L) n Sconj) :
    1 - (1 / 2 : ℝ) ^ u ≤
      eventProb (noisy5Law S L) n
        (fun r => PsiUc u (by omega : 0 < L) Sconj g r = true) := by
  by_cases hL17 : L ≤ 17
  · exact PsiUc_accept_small_rotate_le S hSL hL hL17 hn hu hnth28 hnth29 g d hg
      Sconj hgate hprim (hS hL17)
  · exact PsiUc_accept_large_rotate_noQ_le S hSL (by omega) hn hu hnth28 hnth29 g d hg
      Sconj hgate hprim

/-! ## 5. `Sconj` is irrelevant at `L >= 18` -/

/-- At `L >= 18` the abstract `(S)` parameter is semantically irrelevant:
the conjunct `(L <= 17 -> Sconj r)` is vacuous.  (So the packet item
"discharge the remaining `Sconj`-type hypothesis" has no content at
`L >= 18`: there is no such hypothesis.) -/
theorem otherConj_congr_of_large {L n : ℕ} (u : ℕ) (hL : 0 < L) (hL18 : 18 ≤ L)
    (Sconj Sconj' : (Fin n → DNARead L) → Prop) (g : DNARead L)
    (r : Fin n → DNARead L) :
    otherConj u hL Sconj g r ↔ otherConj u hL Sconj' g r := by
  unfold otherConj
  have h1 : ¬ (L ≤ 17) := by omega
  simp [h1]

end

end AssemblyP1.Noisy5BLGuardQ6
