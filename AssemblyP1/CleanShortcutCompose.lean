import AssemblyP1.CleanShortcut
import AssemblyP1.CleanGeneratorBudget
import AssemblyP1.CleanFullLength
import AssemblyP1.PopulationReduction

/-! Composition of the early full-length shortcut with an arbitrary base
estimator (Milestone 1, #506).

* At `G = L` the shortcut always succeeds on a nonzero iid likelihood: every
  read is a rotation of the first, and the first read is the genome.
* At `G > L` the shortcut's false-positive probability is
  `(1 - 1/G)^m` for `n = 1 + m` reads, so the composed estimator's error is at
  most that plus the base estimator's error, by a union bound.
* Zero reads keep an explicit fallback; the shortcut is never claimed there.

Reads are indexed exactly as in `CleanShortcut.rotation_shortcut_tail`:
`r (Fin.natAdd 1 i)` for `i : Fin m` and `r (Fin.castAdd m 0)` for the first
read.
-/

namespace AssemblyP1.CleanShortcutCompose

open Finset FiniteReadRecovery FiniteReadRecoveryGenome
open SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open PopulationReduction CleanShortcut ResearchPopulation
open scoped Classical BigOperators

/-! ## Zero reads: explicit fallback -/

/-- With zero reads the composed estimator returns the supplied fallback. -/
noncomputable def composeZero {L : ℕ} (fallback : DNAGenome) :
    (Fin 0 → DNARead L) → DNAGenome :=
  fun _ => fallback

@[simp] theorem composeZero_apply {L : ℕ} (fallback : DNAGenome)
    (r : Fin 0 → DNARead L) : composeZero fallback r = fallback := rfl

/-! ## Full-length windows are rotations of each other -/

/-- Two full-length windows of the same circular genome are rotations of each
other. -/
theorem window_rot_full {α : Type} [DecidableEq α] (S : Genome α)
    (a b : Fin S.len) :
    RotEquiv S.len_pos (S.window S.len a) (S.window S.len b) := by
  refine ⟨b.val + S.len - a.val, fun i => ?_⟩
  show S.window S.len a ⟨(i.val + (b.val + S.len - a.val)) % S.len, _⟩ =
    S.window S.len b i
  simp only [Genome.window]
  unfold Genome.cycl
  have hmod : (a.val + (i.val + (b.val + S.len - a.val)) % S.len) % S.len =
      (b.val + i.val) % S.len := by
    have ha : a.val ≤ S.len := a.isLt.le
    calc
      (a.val + (i.val + (b.val + S.len - a.val)) % S.len) % S.len
          = (a.val % S.len +
              (i.val + (b.val + S.len - a.val)) % S.len) % S.len := by
            rw [Nat.mod_eq_of_lt a.isLt]
      _ = (a.val + (i.val + (b.val + S.len - a.val))) % S.len := by
            rw [← Nat.add_mod]
      _ = (b.val + i.val + S.len) % S.len := by
            congr 1
            omega
      _ = (b.val + i.val) % S.len := Nat.add_mod_right _ _
  exact congrArg S.sym (Fin.ext hmod)

/-- A positive read law at full length is realized by some start. -/
theorem exists_window_of_readLaw_pos (S : DNAGenome) (w : DNARead S.len)
    (hw : 0 < readLaw S S.len w) : ∃ s : Fin S.len, S.window S.len s = w := by
  have hcount : 0 < readCount S S.len w := by
    have he := circularReadPMF_eq_count S S.len w
    have hw' : 0 < circularReadPMF S S.len w := hw
    have hpos : 0 < ((readCount S S.len w : ℕ) : ℝ) / ((S.len : ℕ) : ℝ) := by
      rwa [he] at hw'
    have hlen : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
    rcases div_pos_iff.mp hpos with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact_mod_cast h1
    · linarith
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hcount
  exact ⟨s, (Finset.mem_filter.mp hs).2⟩

/-- **Full-length shortcut success.** On every nonzero iid likelihood sample at
`G = L`, all reads are rotations of the first and the shortcut output (the
first read) is the genome. -/
theorem shortcut_succeeds_full_length (S : DNAGenome) (m : ℕ)
    (r : Fin (1 + m) → DNARead S.len)
    (hr : tupleLikelihood (readLaw S S.len) (1 + m) r ≠ 0) :
    (∀ i : Fin m, RotEquiv S.len_pos (r (Fin.natAdd 1 i)) (r (Fin.castAdd m 0))) ∧
      IsRotation (CleanFullLength.readGenome S.len_pos (r (Fin.castAdd m 0))) S := by
  have hfac (i : Fin (1 + m)) : readLaw S S.len (r i) ≠ 0 := by
    intro h0
    apply hr
    unfold tupleLikelihood
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  have hpos (i : Fin (1 + m)) : 0 < readLaw S S.len (r i) :=
    lt_of_le_of_ne ((circularReadPMF_isPmf S S.len).1 _) (Ne.symm (hfac i))
  constructor
  · intro i
    obtain ⟨s1, hs1⟩ := exists_window_of_readLaw_pos S _ (hpos (Fin.natAdd 1 i))
    obtain ⟨s0, hs0⟩ := exists_window_of_readLaw_pos S _ (hpos (Fin.castAdd m 0))
    rw [← hs1, ← hs0]
    exact window_rot_full S s1 s0
  · exact CleanFullLength.supported_full_read_rotation S _ (hpos (Fin.castAdd m 0))

/-! ## Union bound for the composed estimator at `G > L` -/

/-- The composed estimator for `1 + m` reads: run the full-length shortcut when
all reads are rotations of the first, otherwise use the base estimator. -/
noncomputable def composeSucc {L : ℕ} (hL : 0 < L) (m : ℕ)
    (base : (Fin (1 + m) → DNARead L) → DNAGenome)
    (r : Fin (1 + m) → DNARead L) : DNAGenome :=
  if (∀ i : Fin m, RotEquiv hL (r (Fin.natAdd 1 i)) (r (Fin.castAdd m 0)))
  then CleanFullLength.readGenome hL (r (Fin.castAdd m 0))
  else base r

/-- **Shortcut/base union bound.** For a primitive truth with `L < G`, the
composed estimator's error is at most the shortcut false-positive probability
`(1-1/G)^m` plus the base estimator's error. -/
theorem composeSucc_error_bound (S : DNAGenome) (L m : ℕ) (hL : 0 < L)
    (hLG : L < S.len) (hp : S.IsPrimitive)
    (base : (Fin (1 + m) → DNARead L) → DNAGenome) (δ : ℝ)
    (hbase : eventProb (readLaw S L) (1 + m)
      (fun r => ¬ IsRotation (base r) S) ≤ δ) :
    eventProb (readLaw S L) (1 + m)
      (fun r => ¬ IsRotation (composeSucc hL m base r) S) ≤
      (1 - 1 / (S.len : ℝ)) ^ m + δ := by
  have hshort := CleanShortcut.rotation_shortcut_tail S L m hL hLG hp
  have hsub : ∀ r : Fin (1 + m) → DNARead L,
      ¬ IsRotation (composeSucc hL m base r) S →
      ((∀ i : Fin m, RotEquiv hL (r (Fin.natAdd 1 i)) (r (Fin.castAdd m 0))) ∨
        ¬ IsRotation (base r) S) := by
    intro r hr
    by_cases hfire : ∀ i : Fin m, RotEquiv hL (r (Fin.natAdd 1 i)) (r (Fin.castAdd m 0))
    · exact Or.inl hfire
    · right
      intro hcorr
      apply hr
      unfold composeSucc
      rw [ite_eq_right hfire]
      exact hcorr
  have hmono : eventProb (readLaw S L) (1 + m)
      (fun r => ¬ IsRotation (composeSucc hL m base r) S) ≤
      eventProb (readLaw S L) (1 + m)
        (fun r => ((∀ i : Fin m, RotEquiv hL (r (Fin.natAdd 1 i)) (r (Fin.castAdd m 0))) ∨
          ¬ IsRotation (base r) S)) := by
    unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    by_cases hb : ¬ IsRotation (composeSucc hL m base r) S
    · have hg := hsub r hb
      rw [ite_eq_left hb, ite_eq_left hg]
    · rw [ite_eq_right hb]
      split_ifs
      · exact tupleLikelihood_nonneg _ _ _ (circularReadPMF_isPmf S L).1
      · exact le_rfl
  have hor : eventProb (readLaw S L) (1 + m)
        (fun r => ((∀ i : Fin m, RotEquiv hL (r (Fin.natAdd 1 i)) (r (Fin.castAdd m 0))) ∨
          ¬ IsRotation (base r) S)) ≤
      eventProb (readLaw S L) (1 + m)
        (fun r => ∀ i : Fin m, RotEquiv hL (r (Fin.natAdd 1 i)) (r (Fin.castAdd m 0))) +
      eventProb (readLaw S L) (1 + m) (fun r => ¬ IsRotation (base r) S) := by
    unfold eventProb
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    by_cases hE : ∀ i : Fin m, RotEquiv hL (r (Fin.natAdd 1 i)) (r (Fin.castAdd m 0))
    · rw [ite_eq_left (Or.inl hE), ite_eq_left hE]
      by_cases hF : ¬ IsRotation (base r) S <;> simp [hF]
      linarith [tupleLikelihood_nonneg (readLaw S L) (1 + m) r (circularReadPMF_isPmf S L).1]
    · rw [ite_eq_right hE]
      by_cases hF : ¬ IsRotation (base r) S
      · have hF' : (fun r => ¬ IsRotation (base r) S) r := hF
        rw [ite_eq_left (Or.inr hF), ite_eq_left hF']
        linarith [tupleLikelihood_nonneg (readLaw S L) (1 + m) r
          (circularReadPMF_isPmf S L).1]
      · have hFn : ¬ (fun r => ¬ IsRotation (base r) S) r := hF
        rw [ite_eq_right (fun h => h.elim hE hFn)]
        simp only [hFn, ite_false]
        positivity
  exact hmono.trans (hor.trans (add_le_add hshort hbase))

/-- Budgeted form: `m ≥ G t` and the base error at most `δ` give total error
`exp(-t) + δ`. -/
theorem composeSucc_budget (S : DNAGenome) (L m : ℕ) (hL : 0 < L)
    (hLG : L < S.len) (hp : S.IsPrimitive)
    (base : (Fin (1 + m) → DNARead L) → DNAGenome) (t δ δtotal : ℝ)
    (hm : (S.len : ℝ) * t ≤ m)
    (hbase : eventProb (readLaw S L) (1 + m)
      (fun r => ¬ IsRotation (base r) S) ≤ δ)
    (hbudget : Real.exp (-t) + δ ≤ δtotal) :
    eventProb (readLaw S L) (1 + m)
      (fun r => ¬ IsRotation (composeSucc hL m base r) S) ≤ δtotal := by
  have hg : (0 : ℝ) < S.len := by exact_mod_cast S.len_pos
  have hb : 0 ≤ 1 - 1 / (S.len : ℝ) := by
    have h1 : (1 : ℝ) ≤ S.len := by exact_mod_cast S.len_pos
    have h2 : 1 / (S.len : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hg]
      linarith
    linarith
  have hshort : (1 - 1 / (S.len : ℝ)) ^ m ≤ Real.exp (-t) := by
    calc
      (1 - 1 / (S.len : ℝ)) ^ m
          ≤ (Real.exp (-(1 / (S.len : ℝ)))) ^ m := pow_le_pow_left₀ hb
            (by linarith [Real.add_one_le_exp (-(1 / (S.len : ℝ)))]) m
      _ = Real.exp (-(m : ℝ) / (S.len : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by
            have h := (le_div_iff₀ hg).mpr (show t * (S.len : ℝ) ≤ m by
              simpa [mul_comm] using hm)
            rw [neg_div]
            exact neg_le_neg h)
  exact (composeSucc_error_bound S L m hL hLG hp base δ hbase).trans
    (le_trans (add_le_add hshort le_rfl) hbudget)

#print axioms composeZero_apply
#print axioms window_rot_full
#print axioms shortcut_succeeds_full_length
#print axioms composeSucc_error_bound
#print axioms composeSucc_budget

end AssemblyP1.CleanShortcutCompose
