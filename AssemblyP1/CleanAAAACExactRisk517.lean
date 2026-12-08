import AssemblyP1.CleanAAAACExactRisk517Certificate
import AssemblyP1.KnownLengthIdentifiability
import AssemblyP1.ExactMLFiniteRisk
import AssemblyP1.ResearchRecovery

/-!
# Exact clean `AAAAC` strict-ML failure probability at `L = 2` (#517)

The truth is `S = AAAAC`, a circular DNA genome of length 5. Reads have
length 2 and are drawn iid from the uniform-start oriented circular read
law. The competitor family is **every** same-length circular DNA genome
that is not a rotation of `S`, i.e. every wrong rotation class.

The failure event, with ties counted as failure, is
`wrongEvent (readLaw S 2) (readLawFamily (alternatives S) 2) n`.

The exact probabilities are `13/25` at `n = 2` and `71/125` at `n = 3`.
The proof is the finite case split recorded in
`docs/research/sharp-finite-ml-error-517.md`: the truth projects to
`AA, AC, CA` with counts `(3,1,1)`, and every nonrotational competitor is
dominated by `AAAAA`, `AAACC` or `AACAC`. The exhaustive dominance
certificate is kernel-checked in
`AssemblyP1.CleanAAAACExactRisk517Certificate`.
-/

namespace AssemblyP1.CleanAAAACExactRisk517

open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchStatistics
open FiniteReadRecovery FiniteReadRecoveryGenome ExactReadLikelihood
open KnownLengthIdentifiability
open scoped Classical BigOperators

/-- The clean truth `AAAAC` as an actual circular DNA genome. -/
def S : DNAGenome := ⟨5, by decide, S5⟩

/-- The competitor `AAAAA`, realizing projected counts `(5,0,0)`. -/
def D0 : DNAGenome := ⟨5, by decide, ![0,0,0,0,0]⟩

/-- The competitor `AACAC`, realizing projected counts `(1,2,2)`. -/
def D2 : DNAGenome := ⟨5, by decide, ![0,0,1,0,1]⟩

/-- The three positive read types of the truth. -/
def words : Fin 3 → DNARead 2 := ![aa, ac, ca]

theorem words_injective : Function.Injective words := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [words, aa, ac, ca]

/-- Multiplicity of a read type in an observed tuple. -/
def mult {n : ℕ} (r : Fin n → DNARead 2) (j : Fin 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => r i = words j)).card

theorem lawS_aa : readLaw S 2 aa = 3/5 := by
  rw [readLaw, circularReadPMF_eq_count]
  have h : (Finset.univ.filter (fun t : Fin S.len => S.window 2 t = aa)).card = 3 := by
    decide
  rw [h]
  norm_num [S]

theorem lawS_ac : readLaw S 2 ac = 1/5 := by
  rw [readLaw, circularReadPMF_eq_count]
  have h : (Finset.univ.filter (fun t : Fin S.len => S.window 2 t = ac)).card = 1 := by
    decide
  rw [h]
  norm_num [S]

theorem lawS_ca : readLaw S 2 ca = 1/5 := by
  rw [readLaw, circularReadPMF_eq_count]
  have h : (Finset.univ.filter (fun t : Fin S.len => S.window 2 t = ca)).card = 1 := by
    decide
  rw [h]
  norm_num [S]

/-- The truth's positive read types. -/
theorem range_of_pos {w : DNARead 2} (h : 0 < readLaw S 2 w) :
    w = aa ∨ w = ac ∨ w = ca := by
  have hcount : ∀ w : DNARead 2, readCount S 2 w = cnt S5 w := by decide
  have hcnt : cnt S5 w ≠ 0 := by
    intro hz
    have hzero : readLaw S 2 w = 0 := by
      rw [readLaw, circularReadPMF_eq_count]
      change ((readCount S 2 w : ℝ) / (S.len : ℝ)) = 0
      rw [hcount w, hz]
      simp
    exact h.ne' hzero
  by_contra hcon
  push Not at hcon
  obtain ⟨h1,h2,h3⟩ := hcon
  exact hcnt ((by decide : ∀ w : DNARead 2, w ≠ aa → w ≠ ac → w ≠ ca → cnt S5 w = 0)
    w h1 h2 h3)

/-- IsRotation for length-5 genomes is the finite rotation predicate. -/
theorem isRotation_iff (D : DNAGenome) (hlen : D.len = 5) :
    IsRotation D S ↔ isRot5 (fun i => D.sym ⟨i.val, by omega⟩) := by
  rcases D with ⟨G,hG,d⟩
  change G = 5 at hlen
  subst G
  rw [ResearchPopulation.rotation_iff_transport]
  simp only [S]
  constructor
  · rintro ⟨h, k, hk⟩
    refine ⟨⟨k % 5, Nat.mod_lt _ (by decide)⟩, fun i => ?_⟩
    have hki := hk i
    simpa [PopulationReduction.RotEquiv, S5, Nat.add_mod] using hki
  · rintro ⟨k, hk⟩
    refine ⟨trivial, k.val, fun i => ?_⟩
    have hki := hk i
    simpa [PopulationReduction.RotEquiv, S5, Nat.add_mod] using hki

/-- Multiplicities of the truth's three positive read types. -/
theorem countsS (j : Fin 3) : readCount S 2 (words j) = ![3,1,1] j := by
  fin_cases j <;> decide

/-- A length-5 competitor's read multiplicity is the spelling multiplicity. -/
theorem readCount_eq_cnt (D : DNAGenome) (hlen : D.len = 5) (w : DNARead 2) :
    readCount D 2 w = cnt (fun i => D.sym ⟨i.val, by omega⟩) w := by
  rcases D with ⟨G,hG,d⟩
  change G = 5 at hlen
  subst G
  unfold readCount cnt
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro r _
  have hwin : (⟨5,hG,d⟩ : DNAGenome).window 2 r = win5 d r := by
    funext j
    apply Fin.ext
    rfl
  rw [hwin]

/-- Group a tuple product by the observed read type. -/
theorem prod_fiber {n : ℕ} (g : DNARead 2 → ℝ) (r : Fin n → DNARead 2) :
    (∏ i : Fin n, g (r i)) =
      ∏ w : DNARead 2,
        g w ^ (Finset.univ.filter (fun i : Fin n => r i = w)).card := by
  classical
  rw [← Finset.prod_fiberwise (s := Finset.univ) (g := r)
    (f := fun i : Fin n => g (r i))]
  apply Finset.prod_congr rfl
  intro w _
  rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
  rw [Finset.prod_const]

/-- On tuples supported on the truth's three positive read types, only those
three fibers contribute. -/
theorem prod_range {n : ℕ} (g : DNARead 2 → ℝ) (r : Fin n → DNARead 2)
    (hr : ∀ i, r i = aa ∨ r i = ac ∨ r i = ca) :
    (∏ i : Fin n, g (r i)) =
      ∏ j : Fin 3, g (words j) ^ mult r j := by
  classical
  have hfilter (w : DNARead 2) (hw : w ∉ Finset.univ.image words) :
      (Finset.univ.filter (fun i : Fin n => r i = w)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    apply hw
    have hri := (Finset.mem_filter.mp hi).2
    rcases hr i with h | h | h
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by rw [← hri, h]; rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [← hri, h]; rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, by rw [← hri, h]; rfl⟩
  rw [prod_fiber]
  have hsub : (Finset.univ.image words) ⊆ (Finset.univ : Finset (DNARead 2)) :=
    Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_image (words_injective.injOn)]
    apply Finset.prod_congr rfl
    intro j _
    rw [mult]
  · intro w _ hw'
    rw [hfilter w hw', pow_zero]

/-- Multiplicities of a supported tuple sum to the sample size. -/
theorem sum_mult {n : ℕ} (r : Fin n → DNARead 2)
    (hr : ∀ i, r i = aa ∨ r i = ac ∨ r i = ca) :
    mult r 0 + mult r 1 + mult r 2 = n := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.univ.image words) (g := r)
  rw [Finset.sum_image (words_injective.injOn)] at h
  rw [Fin.sum_univ_three] at h
  have hf : (Finset.univ.filter (fun i : Fin n => r i ∈ Finset.univ.image words)) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro i _
    rcases hr i with h | h | h
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by rw [h]; rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by rw [h]; rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, by rw [h]; rfl⟩
  rw [hf, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Tuple likelihood of a supported observation under a length-5 genome. -/
theorem tuple_law_eq {n : ℕ} (D : DNAGenome) (hDlen : D.len = 5)
    (r : Fin n → DNARead 2) (hr : ∀ i, r i = aa ∨ r i = ac ∨ r i = ca) :
    tupleLikelihood (readLaw D 2) n r =
      ∏ j : Fin 3, ((readCount D 2 (words j) : ℝ) / 5) ^ mult r j := by
  rw [tupleLikelihood, prod_range (fun w => readLaw D 2 w) r hr]
  apply Finset.prod_congr rfl
  intro j _
  rw [readLaw, circularReadPMF_eq_count]
  have h5 : (D.len : ℝ) = 5 := by exact_mod_cast hDlen
  rw [h5]
  change ((readCount D 2 (words j) : ℝ) / 5) ^ mult r j = _
  rfl

/-- The truth's tuple likelihood on a supported observation. -/
theorem tuple_truth_eq {n : ℕ} (r : Fin n → DNARead 2)
    (hr : ∀ i, r i = aa ∨ r i = ac ∨ r i = ca) :
    tupleLikelihood (readLaw S 2) n r =
      ∏ j : Fin 3, (((![3,1,1] : Fin 3 → ℕ) j : ℝ) / 5) ^ mult r j := by
  rw [tuple_law_eq S rfl r hr]
  apply Finset.prod_congr rfl
  intro j _
  rw [countsS]

/-- A competitor beating the truth forces the projected count inequality of
the exhaustive certificate. -/
theorem count_inequality {n : ℕ} (D : DNAGenome) (hDlen : D.len = 5)
    (r : Fin n → DNARead 2) (hr : ∀ i, r i = aa ∨ r i = ac ∨ r i = ca)
    (hle : tupleLikelihood (readLaw S 2) n r ≤
      tupleLikelihood (readLaw D 2) n r) :
    (readCount D 2 aa) ^ (mult r 0) *
        (readCount D 2 ac) ^ (mult r 1) *
        (readCount D 2 ca) ^ (mult r 2) ≥ 3 ^ (mult r 0) := by
  rw [tuple_truth_eq r hr, tuple_law_eq D hDlen r hr] at hle
  have hsplit : ∀ c : Fin 3 → ℕ,
      (∏ j : Fin 3, ((c j : ℝ) / 5) ^ mult r j) =
        (∏ j : Fin 3, (c j : ℝ) ^ mult r j) /
          (∏ j : Fin 3, (5:ℝ) ^ mult r j) := by
    intro c
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [div_pow]
  rw [hsplit (fun j => readCount D 2 (words j)),
    hsplit (fun j => (![3,1,1] : Fin 3 → ℕ) j)] at hle
  have hsum := sum_mult r hr
  have hden : (∏ j : Fin 3, (5:ℝ) ^ mult r j) = 5 ^ n := by
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_three, hsum]
  rw [hden] at hle
  have h5 : (0:ℝ) < 5 ^ n := pow_pos (by norm_num) n
  have hreal : (3:ℝ) ^ (mult r 0) ≤
      (readCount D 2 aa : ℝ) ^ (mult r 0) *
        (readCount D 2 ac : ℝ) ^ (mult r 1) *
        (readCount D 2 ca : ℝ) ^ (mult r 2) := by
    have h := (div_le_div_iff_of_pos_right h5).mp hle
    rw [Fin.prod_univ_three, Fin.prod_univ_three] at h
    norm_num [words, aa, ac, ca] at h
    exact h
  exact_mod_cast hreal

/-- Natural-number form of the `n = 2` certificate. -/
theorem cert_two : ∀ f : Fin 5 → DNA, ¬ isRot5 f → ∀ k0 k1 k2 : ℕ,
    k0 + k1 + k2 = 2 →
    cnt f aa ^ k0 * cnt f ac ^ k1 * cnt f ca ^ k2 ≥ 3 ^ k0 →
    k0 = 2 ∨ 6 ^ k0 ≤ 2 ^ 2 := by
  intro f hf k0 k1 k2 hsum hprod
  have h0 : k0 < 3 := by omega
  have h1 : k1 < 3 := by omega
  have h2 : k2 < 3 := by omega
  have h := exhaustive_certificate_two f hf ⟨k0,h0⟩ ⟨k1,h1⟩ ⟨k2,h2⟩
    (by simpa using hsum) (by simpa using hprod)
  simpa using h

/-- Natural-number form of the `n = 3` certificate. -/
theorem cert_three : ∀ f : Fin 5 → DNA, ¬ isRot5 f → ∀ k0 k1 k2 : ℕ,
    k0 + k1 + k2 = 3 →
    cnt f aa ^ k0 * cnt f ac ^ k1 * cnt f ca ^ k2 ≥ 3 ^ k0 →
    k0 = 3 ∨ 6 ^ k0 ≤ 2 ^ 3 := by
  intro f hf k0 k1 k2 hsum hprod
  have h0 : k0 < 4 := by omega
  have h1 : k1 < 4 := by omega
  have h2 : k2 < 4 := by omega
  have h := exhaustive_certificate_three f hf ⟨k0,h0⟩ ⟨k1,h1⟩ ⟨k2,h2⟩
    (by simpa using hsum) (by simpa using hprod)
  simpa using h

/-- If a wrong same-length competitor beats the truth, then either every read
is `AA` or `6 ^ (#AA) ≤ 2 ^ n`. This is the pointwise dominance consequence of
the exhaustive certificate. -/
theorem failure_subset_of_cert {n : ℕ}
    (cert : ∀ f : Fin 5 → DNA, ¬ isRot5 f → ∀ k0 k1 k2 : ℕ,
      k0 + k1 + k2 = n →
      cnt f aa ^ k0 * cnt f ac ^ k1 * cnt f ca ^ k2 ≥ 3 ^ k0 →
      k0 = n ∨ 6 ^ k0 ≤ 2 ^ n)
    (r : Fin n → DNARead 2)
    (hr : ∀ i, r i = aa ∨ r i = ac ∨ r i = ca) :
    wrongEvent (readLaw S 2)
        (readLawFamily (KnownLengthIdentifiability.alternatives S) 2) n r →
      (∀ i, r i = aa) ∨ 6 ^ mult r 0 ≤ 2 ^ n := by
  rintro ⟨q, hq, hle⟩
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hDlen, hDrot⟩ := (KnownLengthIdentifiability.mem_alternatives S D).mp hD
  have hD5 : D.len = 5 := by simpa [S] using hDlen
  let f : Fin 5 → DNA := fun i => D.sym ⟨i.val, by omega⟩
  have hci := count_inequality D hD5 r hr hle
  have hcnt : ∀ j : Fin 3, readCount D 2 (words j) = cnt f (words j) :=
    fun j => readCount_eq_cnt D hD5 (words j)
  have hcnt0 : readCount D 2 aa = cnt f aa := by simpa [words] using hcnt 0
  have hcnt1 : readCount D 2 ac = cnt f ac := by simpa [words] using hcnt 1
  have hcnt2 : readCount D 2 ca = cnt f ca := by simpa [words] using hcnt 2
  have hci' : cnt f aa ^ mult r 0 * cnt f ac ^ mult r 1 * cnt f ca ^ mult r 2 ≥
      3 ^ mult r 0 := by
    simpa [hcnt0, hcnt1, hcnt2] using hci
  have hnon : ¬ isRot5 f := by
    intro h
    exact hDrot ((isRotation_iff D hD5).mpr h)
  have hsum := sum_mult r hr
  rcases cert f hnon (mult r 0) (mult r 1) (mult r 2) hsum hci' with hk | hk
  · left
    have hcard : (Finset.univ : Finset (Fin n)).card =
        (Finset.univ.filter (fun i : Fin n => r i = aa)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hk.symm
    have hfilter : (Finset.univ.filter (fun i : Fin n => r i = aa)) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.le
    intro i
    have hi : i ∈ Finset.univ.filter (fun i : Fin n => r i = aa) := by
      rw [hfilter]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · exact Or.inr hk

/-- A read type outside the truth's support has probability zero. -/
theorem readLaw_eq_zero_of_not_range {w : DNARead 2}
    (h : w ≠ aa ∧ w ≠ ac ∧ w ≠ ca) : readLaw S 2 w = 0 := by
  by_contra hne
  have hpos : 0 < readLaw S 2 w :=
    lt_of_le_of_ne ((circularReadPMF_isPmf S 2).1 w) (Ne.symm hne)
  rcases range_of_pos hpos with h' | h' | h' <;> tauto

/-- Summing an event over all tuples can be done over the truth's support,
indexed by `Fin 3`. -/
theorem eventProb_eq_sum_over_words {n : ℕ}
    (E : (Fin n → DNARead 2) → Prop) [DecidablePred E] :
    eventProb (readLaw S 2) n E =
      ∑ t : Fin n → Fin 3,
        if E (fun i => words (t i)) then
          ∏ i : Fin n, readLaw S 2 (words (t i)) else 0 := by
  classical
  let lift : (Fin n → Fin 3) → (Fin n → DNARead 2) := fun t i => words (t i)
  have hlift : Function.Injective lift :=
    fun x y h => funext fun i => words_injective (congrFun h i)
  unfold eventProb
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hlift h)]
    apply Finset.sum_congr rfl
    intro t _
    simp [lift, tupleLikelihood]
  · intro r _ hr
    have hnot : ∃ i, r i ∉ Set.range words := by
      by_contra h
      push Not at h
      choose t ht using h
      exact hr (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, funext ht⟩)
    obtain ⟨i, hi⟩ := hnot
    have hzero : readLaw S 2 (r i) = 0 := by
      apply readLaw_eq_zero_of_not_range
      refine ⟨?_, ?_, ?_⟩
      · intro h; apply hi; rw [h]; exact ⟨0, rfl⟩
      · intro h; apply hi; rw [h]; exact ⟨1, rfl⟩
      · intro h; apply hi; rw [h]; exact ⟨2, rfl⟩
    unfold tupleLikelihood
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    simp

/-- Multiplicity as a sum of indicators, convenient for concrete enumeration. -/
theorem mult_eq_sum {n : ℕ} (r : Fin n → DNARead 2) (j : Fin 3) :
    mult r j = ∑ i : Fin n, if r i = words j then 1 else 0 := by
  rw [mult]
  exact (Finset.sum_boole (fun i => r i = words j) Finset.univ).symm

/-- Event probabilities depend only on the event, not on its decision procedure. -/
theorem eventProb_congr {W : Type*} [Fintype W] {p : W → ℝ} {n : ℕ}
    {E F : (Fin n → W) → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ r, E r ↔ F r) : eventProb p n E = eventProb p n F := by
  unfold eventProb
  apply Finset.sum_congr rfl
  intro r _
  by_cases hE : E r
  · have hF : F r := (h r).mp hE
    simp [hE, hF]
  · have hF : ¬ F r := fun hF => hE ((h r).mpr hF)
    simp [hE, hF]

/-- The event that all reads are `AA`. -/
def E0 {n : ℕ} (r : Fin n → DNARead 2) : Prop := ∀ i, r i = aa

/-- The event `6 ^ (#AA) ≤ 2 ^ n`. -/
def E2 {n : ℕ} (r : Fin n → DNARead 2) : Prop := 6 ^ mult r 0 ≤ 2 ^ n

/-- Enumeration of two-slot index words. -/
def enc2 (p : Fin 3 × Fin 3) : Fin 2 → Fin 3 := ![p.1,p.2]

/-- Enumeration of three-slot index words. -/
def enc3 (p : Fin 3 × Fin 3 × Fin 3) : Fin 3 → Fin 3 := ![p.1,p.2.1,p.2.2]

theorem words_eq_aa (j : Fin 3) : (words j = aa) ↔ j = 0 := by
  fin_cases j <;> simp [words, aa, ac, ca]

theorem words_eq_ac (j : Fin 3) : (words j = ac) ↔ j = 1 := by
  fin_cases j <;> simp [words, aa, ac, ca]

theorem words_eq_ca (j : Fin 3) : (words j = ca) ↔ j = 2 := by
  fin_cases j <;> simp [words, aa, ac, ca]

theorem readLaw_words (j : Fin 3) :
    readLaw S 2 (words j) = ![3/5, 1/5, 1/5] j := by
  fin_cases j <;> simp [words, lawS_aa, lawS_ac, lawS_ca]

theorem mult_enc2 (p : Fin 3 × Fin 3) (j : Fin 3) :
    mult (fun i => words (enc2 p i)) j =
      (if p.1 = j then 1 else 0) + (if p.2 = j then 1 else 0) := by
  rw [mult_eq_sum, Fin.sum_univ_two]
  simp [enc2, words_injective.eq_iff]

theorem mult_enc3 (p : Fin 3 × Fin 3 × Fin 3) (j : Fin 3) :
    mult (fun i => words (enc3 p i)) j =
      (if p.1 = j then 1 else 0) + (if p.2.1 = j then 1 else 0) +
        (if p.2.2 = j then 1 else 0) := by
  rw [mult_eq_sum, Fin.sum_univ_three]
  simp [enc3, words_injective.eq_iff]

theorem enc2_injective : Function.Injective enc2 := by decide

theorem enc3_injective : Function.Injective enc3 := by decide

/-- Probability of the all-`AA` event at `n = 2`. -/
theorem eventProb_E0_two :
    eventProb (readLaw S 2) 2 (fun r => E0 r) = 9/25 := by
  rw [eventProb_eq_sum_over_words]
  have hu : (Finset.univ : Finset (Fin 2 → Fin 3)) =
      (Finset.univ : Finset (Fin 3 × Fin 3)).image enc2 := by decide
  rw [hu, Finset.sum_image (fun _ _ _ _ h => enc2_injective h), Fintype.sum_prod_type]
  have haa : readLaw S 2 ![0,0] = 3/5 := lawS_aa
  have hac : readLaw S 2 ![0,1] = 1/5 := lawS_ac
  have hca : readLaw S 2 ![1,0] = 1/5 := lawS_ca
  simp [enc2, E0, words, aa, ac, ca, haa, hac, hca,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  norm_num

/-- Probability of the all-`AA` event at `n = 3`. -/
theorem eventProb_E0_three :
    eventProb (readLaw S 2) 3 (fun r => E0 r) = 27/125 := by
  rw [eventProb_eq_sum_over_words]
  have hu : (Finset.univ : Finset (Fin 3 → Fin 3)) =
      (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).image enc3 := by decide
  rw [hu, Finset.sum_image (fun _ _ _ _ h => enc3_injective h)]
  simp_rw [Fintype.sum_prod_type]
  have haa : readLaw S 2 ![0,0] = 3/5 := lawS_aa
  have hac : readLaw S 2 ![0,1] = 1/5 := lawS_ac
  have hca : readLaw S 2 ![1,0] = 1/5 := lawS_ca
  simp [enc3, E0, words, aa, ac, ca, haa, hac, hca,
    Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.forall_fin_succ]
  norm_num

/-- Probability of the `n = 2` event `6 ^ (#AA) ≤ 2 ^ n`. -/
theorem eventProb_E2_two : eventProb (readLaw S 2) 2 (fun r => E2 r) = 4/25 := by
  rw [eventProb_eq_sum_over_words]
  have hu : (Finset.univ : Finset (Fin 2 → Fin 3)) =
      (Finset.univ : Finset (Fin 3 × Fin 3)).image enc2 := by decide
  rw [hu, Finset.sum_image (fun _ _ _ _ h => enc2_injective h), Fintype.sum_prod_type]
  have hac : readLaw S 2 ![0,1] = 1/5 := lawS_ac
  have hca : readLaw S 2 ![1,0] = 1/5 := lawS_ca
  simp [enc2, E2, mult_eq_sum, words, aa, ac, ca, lawS_aa, hac, hca,
    words_injective.eq_iff, Fin.sum_univ_succ, Fin.prod_univ_succ]
  norm_num

/-- Probability of the `n = 3` event `6 ^ (#AA) ≤ 2 ^ n`. -/
theorem eventProb_E2_three : eventProb (readLaw S 2) 3 (fun r => E2 r) = 44/125 := by
  rw [eventProb_eq_sum_over_words]
  have hu : (Finset.univ : Finset (Fin 3 → Fin 3)) =
      (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).image enc3 := by decide
  rw [hu, Finset.sum_image (fun _ _ _ _ h => enc3_injective h)]
  simp_rw [Fintype.sum_prod_type]
  simp_rw [E2, mult_enc3]
  norm_num [enc3, readLaw_words,
    Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.forall_fin_succ]

/-- `D0 = AAAAA` is not a rotation of the truth. -/
theorem not_rotation_D0 : ¬ IsRotation D0 S := by
  rw [isRotation_iff D0 rfl]
  decide

/-- `D2 = AACAC` is not a rotation of the truth. -/
theorem not_rotation_D2 : ¬ IsRotation D2 S := by
  rw [isRotation_iff D2 rfl]
  decide

/-- The read law of `D0` belongs to the wrong-rotation family. -/
theorem mem_readLaw_D0 :
    readLaw D0 2 ∈ readLawFamily (KnownLengthIdentifiability.alternatives S) 2 :=
  Finset.mem_image.mpr
    ⟨D0, (KnownLengthIdentifiability.mem_alternatives S D0).mpr ⟨rfl, not_rotation_D0⟩, rfl⟩

/-- The read law of `D2` belongs to the wrong-rotation family. -/
theorem mem_readLaw_D2 :
    readLaw D2 2 ∈ readLawFamily (KnownLengthIdentifiability.alternatives S) 2 :=
  Finset.mem_image.mpr
    ⟨D2, (KnownLengthIdentifiability.mem_alternatives S D2).mpr ⟨rfl, not_rotation_D2⟩, rfl⟩

theorem lawD0_aa : readLaw D0 2 aa = 1 := by
  rw [readLaw, circularReadPMF_eq_count]
  have h : (Finset.univ.filter (fun t : Fin D0.len => D0.window 2 t = aa)).card = 5 := by
    decide
  rw [h]
  norm_num [D0]

theorem countsD2 (j : Fin 3) : readCount D2 2 (words j) = ![1,2,2] j := by
  fin_cases j <;> decide

/-- On a positive-probability tuple, every read is one of the truth's three
positive types. -/
theorem range_of_positive_tuple {n : ℕ} (r : Fin n → DNARead 2)
    (hpos : 0 < tupleLikelihood (readLaw S 2) n r) :
    ∀ i, r i = aa ∨ r i = ac ∨ r i = ca := by
  intro i
  apply range_of_pos
  by_contra hle
  have hz : readLaw S 2 (r i) = 0 :=
    le_antisymm (le_of_not_gt hle) ((circularReadPMF_isPmf S 2).1 _)
  have hzero : tupleLikelihood (readLaw S 2) n r = 0 := by
    unfold tupleLikelihood
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz
  linarith

/-- The all-`AA` event is contained in the wrong-competitor event. -/
theorem E0_subset_wrong {n : ℕ} (r : Fin n → DNARead 2) (h : E0 r) :
    wrongEvent (readLaw S 2)
      (readLawFamily (KnownLengthIdentifiability.alternatives S) 2) n r := by
  refine ⟨readLaw D0 2, mem_readLaw_D0, ?_⟩
  unfold tupleLikelihood
  apply Finset.prod_le_prod₀
  · intro i _
    exact (circularReadPMF_isPmf S 2).1 _
  · intro i _
    rw [h i, lawS_aa, lawD0_aa]
    norm_num

theorem lawD2_words (j : Fin 3) :
    readLaw D2 2 (words j) = ![1/5, 2/5, 2/5] j := by
  rw [readLaw, circularReadPMF_eq_count]
  change ((readCount D2 2 (words j) : ℝ) / (D2.len : ℝ)) = _
  have h5 : (D2.len : ℝ) = 5 := by norm_num [D2]
  rw [h5, countsD2]
  fin_cases j <;> norm_num

theorem ratio_words (j : Fin 3) :
    readLaw D2 2 (words j) / readLaw S 2 (words j) = ![1/3, 2, 2] j := by
  rw [lawD2_words, readLaw_words]
  fin_cases j <;> norm_num

/-- The `6 ^ (#AA) ≤ 2 ^ n` event is contained in the wrong-competitor event. -/
theorem E2_subset_wrong {n : ℕ} (r : Fin n → DNARead 2)
    (hr : ∀ i, r i = aa ∨ r i = ac ∨ r i = ca) (h : E2 r) :
    wrongEvent (readLaw S 2)
      (readLawFamily (KnownLengthIdentifiability.alternatives S) 2) n r := by
  refine ⟨readLaw D2 2, mem_readLaw_D2, ?_⟩
  unfold tupleLikelihood
  have hp : ∀ i, 0 < readLaw S 2 (r i) := by
    intro i
    rcases hr i with h' | h' | h'
    · rw [h']; norm_num [lawS_aa]
    · rw [h']; norm_num [lawS_ac]
    · rw [h']; norm_num [lawS_ca]
  have hk := sum_mult r hr
  have hk0le : mult r 0 ≤ n := by omega
  have hsum2 : mult r 1 + mult r 2 = n - mult r 0 := by omega
  have h3 : 3 ^ mult r 0 ≤ 2 ^ (mult r 1 + mult r 2) := by
    have h2 : 6 ^ mult r 0 ≤ 2 ^ n := h
    have hsplit : 2 ^ n = 2 ^ mult r 0 * 2 ^ (n - mult r 0) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit, show 6 = 2 * 3 by norm_num, mul_pow, hsum2.symm] at h2
    exact le_of_mul_le_mul_left h2 (pow_pos (by norm_num) _)
  have hratio : 1 ≤ ∏ i : Fin n,
      (readLaw D2 2 (r i) / readLaw S 2 (r i)) := by
    rw [prod_range (fun w => readLaw D2 2 w / readLaw S 2 w) r hr]
    rw [Fin.prod_univ_three]
    simp only [ratio_words]
    norm_num
    rw [mul_assoc, ← pow_add]
    rw [show (1/3 : ℝ) ^ mult r 0 = 1 / 3 ^ mult r 0 by rw [div_pow]; norm_num]
    have h3r : (3:ℝ) ^ mult r 0 ≤ 2 ^ (mult r 1 + mult r 2) := by
      exact_mod_cast h3
    have hm := mul_le_mul_of_nonneg_right h3r
      (show (0:ℝ) ≤ 1 / 3 ^ mult r 0 by positivity)
    have hcancel : (3:ℝ) ^ mult r 0 * (1 / 3 ^ mult r 0) = 1 := by
      rw [mul_one_div, div_self (ne_of_gt (pow_pos (by norm_num) _))]
    rw [hcancel] at hm
    linarith [hm]
  calc ∏ i : Fin n, readLaw S 2 (r i)
      = (∏ i : Fin n, readLaw S 2 (r i)) * 1 := by rw [mul_one]
    _ ≤ (∏ i : Fin n, readLaw S 2 (r i)) *
          (∏ i : Fin n, readLaw D2 2 (r i) / readLaw S 2 (r i)) :=
        mul_le_mul_of_nonneg_left hratio
          (Finset.prod_nonneg (fun i _ => (hp i).le))
    _ = ∏ i : Fin n, readLaw S 2 (r i) *
          (readLaw D2 2 (r i) / readLaw S 2 (r i)) := by
        rw [Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, readLaw D2 2 (r i) := by
        apply Finset.prod_congr rfl
        intro i _
        field_simp [ne_of_gt (hp i)]

/-- Event probabilities are nonnegative for a nonnegative mass function. -/
theorem eventProb_nonneg {W : Type*} [Fintype W] (p : W → ℝ) (n : ℕ)
    (E : (Fin n → W) → Prop) [DecidablePred E] (hp : ∀ w, 0 ≤ p w) :
    0 ≤ eventProb p n E := by
  unfold eventProb
  apply Finset.sum_nonneg
  intro t _
  by_cases h : E t
  · simp [h]
    exact tupleLikelihood_nonneg p n t hp
  · simp [h]

/-- Union bound for two events, from the exact union/intersection identity. -/
theorem eventProb_union_le {W : Type*} [Fintype W] (p : W → ℝ) (n : ℕ)
    (A B : (Fin n → W) → Prop) [DecidablePred A] [DecidablePred B]
    (hp : ∀ w, 0 ≤ p w) :
    eventProb p n (fun t => A t ∨ B t) ≤ eventProb p n A + eventProb p n B := by
  unfold eventProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  have hlike := tupleLikelihood_nonneg p n t hp
  by_cases hA : A t
  · by_cases hB : B t <;> simp [hA, hB] <;> linarith
  · by_cases hB : B t <;> simp [hA, hB]

/-- The two events `E0` and `E2` are disjoint at `n = 2,3`. -/
theorem disjoint_E0_E2 (n : ℕ) (hn : n = 2 ∨ n = 3) (r : Fin n → DNARead 2) :
    ¬ (E0 r ∧ E2 r) := by
  rintro ⟨h0, h2⟩
  have hf : (Finset.univ.filter (fun i : Fin n => r i = words 0)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro i _
    simpa [words] using h0 i
  have hk : mult r 0 = n := by
    unfold mult
    rw [hf, Finset.card_univ, Fintype.card_fin]
  unfold E2 at h2
  rw [hk] at h2
  rcases hn with h | h <;> subst n <;> norm_num at h2

/-- Exact clean failure probability at `n = 2`. -/
theorem failure_two :
    eventProb (readLaw S 2) 2
      (wrongEvent (readLaw S 2)
        (readLawFamily (KnownLengthIdentifiability.alternatives S) 2) 2) = 13/25 := by
  have hp := (circularReadPMF_isPmf S 2).1
  have hupper : eventProb (readLaw S 2) 2
      (wrongEvent (readLaw S 2)
        (readLawFamily (KnownLengthIdentifiability.alternatives S) 2) 2) ≤
      eventProb (readLaw S 2) 2 (fun r => E0 r ∨ E2 r) := by
    apply ExactMLFiniteRisk.positive_event_mono _ 2 _ _ hp
    intro r hpos hwrong
    exact failure_subset_of_cert cert_two r (range_of_positive_tuple r hpos) hwrong
  have hunion : eventProb (readLaw S 2) 2 (fun r => E0 r ∨ E2 r) ≤
      eventProb (readLaw S 2) 2 (fun r => E0 r) +
        eventProb (readLaw S 2) 2 (fun r => E2 r) :=
    eventProb_union_le _ 2 _ _ hp
  have hupper' : eventProb (readLaw S 2) 2
      (wrongEvent (readLaw S 2)
        (readLawFamily (KnownLengthIdentifiability.alternatives S) 2) 2) ≤ 13/25 := by
    have h := hupper.trans hunion
    rw [eventProb_E0_two, eventProb_E2_two] at h
    norm_num at h ⊢
    exact h
  have hdisj : eventProb (readLaw S 2) 2 (fun r => E0 r ∨ E2 r) =
      eventProb (readLaw S 2) 2 (fun r => E0 r) +
        eventProb (readLaw S 2) 2 (fun r => E2 r) := by
    have h := ExactMLFiniteRisk.union_add_inter (readLaw S 2) 2
      (fun r => E0 r) (fun r => E2 r)
    have hzero : eventProb (readLaw S 2) 2 (fun r => E0 r ∧ E2 r) = 0 := by
      unfold eventProb
      apply Finset.sum_eq_zero
      intro r _
      have hd := disjoint_E0_E2 2 (Or.inl rfl) r
      simp [hd]
    linarith
  have hlower : eventProb (readLaw S 2) 2 (fun r => E0 r) +
      eventProb (readLaw S 2) 2 (fun r => E2 r) ≤
      eventProb (readLaw S 2) 2
        (wrongEvent (readLaw S 2)
          (readLawFamily (KnownLengthIdentifiability.alternatives S) 2) 2) := by
    rw [← hdisj]
    apply ExactMLFiniteRisk.positive_event_mono _ 2 _ _ hp
    intro r hpos h
    rcases h with h0 | h2
    · exact E0_subset_wrong r h0
    · exact E2_subset_wrong r (range_of_positive_tuple r hpos) h2
  rw [eventProb_E0_two, eventProb_E2_two] at hlower
  norm_num at hlower ⊢
  exact le_antisymm hupper' hlower

/-- Exact clean failure probability at `n = 3`. -/
theorem failure_three :
    eventProb (readLaw S 2) 3
      (wrongEvent (readLaw S 2)
        (readLawFamily (KnownLengthIdentifiability.alternatives S) 2) 3) = 71/125 := by
  have hp := (circularReadPMF_isPmf S 2).1
  have hupper : eventProb (readLaw S 2) 3
      (wrongEvent (readLaw S 2)
        (readLawFamily (KnownLengthIdentifiability.alternatives S) 2) 3) ≤
      eventProb (readLaw S 2) 3 (fun r => E0 r ∨ E2 r) := by
    apply ExactMLFiniteRisk.positive_event_mono _ 3 _ _ hp
    intro r hpos hwrong
    exact failure_subset_of_cert cert_three r (range_of_positive_tuple r hpos) hwrong
  have hunion : eventProb (readLaw S 2) 3 (fun r => E0 r ∨ E2 r) ≤
      eventProb (readLaw S 2) 3 (fun r => E0 r) +
        eventProb (readLaw S 2) 3 (fun r => E2 r) :=
    eventProb_union_le _ 3 _ _ hp
  have hupper' : eventProb (readLaw S 2) 3
      (wrongEvent (readLaw S 2)
        (readLawFamily (KnownLengthIdentifiability.alternatives S) 2) 3) ≤ 71/125 := by
    have h := hupper.trans hunion
    rw [eventProb_E0_three, eventProb_E2_three] at h
    norm_num at h ⊢
    exact h
  have hdisj : eventProb (readLaw S 2) 3 (fun r => E0 r ∨ E2 r) =
      eventProb (readLaw S 2) 3 (fun r => E0 r) +
        eventProb (readLaw S 2) 3 (fun r => E2 r) := by
    have h := ExactMLFiniteRisk.union_add_inter (readLaw S 2) 3
      (fun r => E0 r) (fun r => E2 r)
    have hzero : eventProb (readLaw S 2) 3 (fun r => E0 r ∧ E2 r) = 0 := by
      unfold eventProb
      apply Finset.sum_eq_zero
      intro r _
      have hd := disjoint_E0_E2 3 (Or.inr rfl) r
      simp [hd]
    linarith
  have hlower : eventProb (readLaw S 2) 3 (fun r => E0 r) +
      eventProb (readLaw S 2) 3 (fun r => E2 r) ≤
      eventProb (readLaw S 2) 3
        (wrongEvent (readLaw S 2)
          (readLawFamily (KnownLengthIdentifiability.alternatives S) 2) 3) := by
    rw [← hdisj]
    apply ExactMLFiniteRisk.positive_event_mono _ 3 _ _ hp
    intro r hpos h
    rcases h with h0 | h2
    · exact E0_subset_wrong r h0
    · exact E2_subset_wrong r (range_of_positive_tuple r hpos) h2
  rw [eventProb_E0_three, eventProb_E2_three] at hlower
  norm_num at hlower ⊢
  exact le_antisymm hupper' hlower

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The true spectrum identifies a unique rotation class. -/
theorem identifiable : GenomeSpectrumFibre.spectrumFibreCard S 2 = 1 := by
  apply (KnownLengthIdentifiability.fibre_one_iff S 2).mpr
  intro D hlen hc
  have h5 : D.len = 5 := by simpa [S] using hlen
  let f : Fin 5 → DNA := fun i => D.sym ⟨i.val,by omega⟩
  have hcert : ∀ f : Fin 5 → DNA,
      cnt f aa = 3 → cnt f ac = 1 → cnt f ca = 1 → isRot5 f := by decide
  apply (isRotation_iff D h5).mpr
  apply hcert
  · rw [← readCount_eq_cnt D h5 aa, hc]
    decide
  · rw [← readCount_eq_cnt D h5 ac, hc]
    decide
  · rw [← readCount_eq_cnt D h5 ca, hc]
    decide

/-- Connect the complete read-law family to the public exact likelihood
failure event, not just a restricted hypothesis set. -/
theorem public_failure_eq (n : ℕ) :
    probability S 2 n (KnownLengthError S 2 n) =
      eventProb (readLaw S 2) n
        (wrongEvent (readLaw S 2)
          (readLawFamily (KnownLengthIdentifiability.alternatives S) 2) n) := by
  classical
  have he : ∀ r : Fin n → DNARead 2, KnownLengthError S 2 n r ↔
      ResearchRecovery.CandidateError S (KnownLengthIdentifiability.alternatives S) 2 n r := by
    intro r
    simp only [KnownLengthError, ResearchRecovery.CandidateError,
      KnownLengthIdentifiability.mem_alternatives]
    aesop
  rw [probability_congr S 2 n _ _ he, ResearchRecovery.candidate_probability_eq]
  rfl

theorem exact_failure_two : probability S 2 2 (KnownLengthError S 2 2) = 13/25 := by
  rw [public_failure_eq, failure_two]

theorem exact_failure_three : probability S 2 3 (KnownLengthError S 2 3) = 71/125 := by
  rw [public_failure_eq, failure_three]

theorem nonmonotone :
    probability S 2 2 (KnownLengthError S 2 2) <
      probability S 2 3 (KnownLengthError S 2 3) := by
  rw [exact_failure_two,exact_failure_three]
  norm_num

#print axioms identifiable
#print axioms exact_failure_two
#print axioms exact_failure_three
#print axioms nonmonotone
#print axioms failure_two
#print axioms failure_three

end AssemblyP1.CleanAAAACExactRisk517
