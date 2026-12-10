import AssemblyP1.ExactMLSupportUnion

/-! Exact all-positive-sample-size strict ML failure for ACGT, L=2. -/
namespace AssemblyP1.CleanACGTExactRisk517

open SourceFaithfulIs ResearchQuestions ResearchPopulation ResearchStatistics
open FiniteReadRecovery FiniteReadRecoveryGenome ExactReadLikelihood
open ExactMLFiniteRisk ExactMLSupportUnion Finset
open scoped Classical BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def truthWord : Fin 4 → DNA := ![0,1,2,3]
def genome (f : Fin 4 → DNA) : DNAGenome := ⟨4, by decide, f⟩
def S := genome truthWord
def rot (f : Fin 4 → DNA) : Prop :=
  ∃ k : Fin 4, ∀ i : Fin 4, f ⟨(i.val+k.val)%4, by omega⟩ = truthWord i

instance (f : Fin 4 → DNA) : Decidable (rot f) := by unfold rot; infer_instance

theorem rotation_iff (f : Fin 4 → DNA) : IsRotation (genome f) S ↔ rot f := by
  unfold IsRotation rot PopulationReduction.RotEquiv
  constructor
  · rintro ⟨h,k,hk⟩
    refine ⟨⟨k % 4, Nat.mod_lt _ (by decide)⟩,?_⟩
    intro i
    simpa [S, genome, Nat.add_mod_mod] using hk i
  · rintro ⟨k,hk⟩
    exact ⟨rfl,k.val,hk⟩

def cnt (f : Fin 4 → DNA) (w : DNARead 2) : ℕ :=
  ((univ : Finset (Fin 4)).filter (fun i => (genome f).window 2 i = w)).card

def edge (j : Fin 4) : DNARead 2 := (S.window 2 j)

def adj (j : Fin 4) (w : DNARead 2) : Prop := w = edge j ∨ w = edge (j+1)
instance (j : Fin 4) (w : DNARead 2) : Decidable (adj j w) := by unfold adj; infer_instance

theorem law_count (f : Fin 4 → DNA) (w : DNARead 2) :
    readLaw (genome f) 2 w = (cnt f w : ℝ)/4 := by
  rw [readLaw,circularReadPMF_eq_count]
  rfl

theorem unit_counts : ∀ w : DNARead 2, cnt truthWord w ≤ 1 := by decide
theorem unit_spectrum : ∀ w : DNARead 2,
    ((univ : Finset (Fin S.len)).filter (fun i => S.window 2 i = w)).card ≤ 1 :=
  unit_counts

theorem cover_certificate : ∀ f : Fin 4 → DNA, ¬ rot f →
    ∃ j : Fin 4, ∀ w : DNARead 2, 0 < cnt truthWord w → 0 < cnt f w → adj j w := by decide

theorem witness_certificate : ∀ j : Fin 4, ∃ f : Fin 4 → DNA,
    ¬ rot f ∧ ∀ w : DNARead 2, adj j w → 0 < cnt f w := by decide

/-- On positive mass tuples, the wrong-candidate support union reduces
to the four adjacent pairs of the true directed cycle. -/
theorem support_reduction (n : ℕ) :
    probability S 2 n (KnownLengthError S 2 n) =
      eventProb (readLaw S 2) n (fun r => ∃ j : Fin 4, ∀ i, adj j (r i)) := by
  classical
  rw [clean_known_length_support S 2 n unit_spectrum]
  have hp := (circularReadPMF_isPmf S 2).1
  apply le_antisymm
  · apply positive_event_mono _ _ _ _ hp
    intro r hpos h
    obtain ⟨D,hD,hr⟩ := h
    obtain ⟨hlen,hrot⟩ := (KnownLengthIdentifiability.mem_alternatives S D).mp hD
    rcases D with ⟨G,hG,f⟩
    change G = 4 at hlen
    subst G
    have hrot' : ¬ rot f := fun h => hrot ((rotation_iff f).mpr h)
    obtain ⟨j,hj⟩ := cover_certificate f hrot'
    refine ⟨j,fun i => ?_⟩
    apply hj
    · have hpi : 0 < readLaw S 2 (r i) := by
        by_contra! hn
        have hz : readLaw S 2 (r i) = 0 := le_antisymm hn (hp _)
        have ht : tupleLikelihood (readLaw S 2) n r = 0 := by
          unfold tupleLikelihood
          exact prod_eq_zero (mem_univ i) hz
        exact (ne_of_gt hpos) ht
      change 0 < readLaw (genome truthWord) 2 (r i) at hpi
      rw [law_count] at hpi
      by_contra! hh
      have he : cnt truthWord (r i) = 0 := by omega
      simp [he] at hpi
    · have hri := hr i
      change 0 < readLaw (genome f) 2 (r i) at hri
      rw [law_count] at hri
      by_contra! hh
      have he : cnt f (r i) = 0 := by omega
      simp [he] at hri
  · apply positive_event_mono _ _ _ _ hp
    intro r _ h
    obtain ⟨j,hj⟩ := h
    obtain ⟨f,hrot,hf⟩ := witness_certificate j
    refine ⟨genome f,(KnownLengthIdentifiability.mem_alternatives S (genome f)).mpr
      ⟨rfl,fun h => hrot ((rotation_iff f).mp h)⟩,fun i => ?_⟩
    rw [law_count]
    exact div_pos (by exact_mod_cast hf _ (hj i)) (by norm_num)

def JSet : Finset (Finset (Fin 4)) :=
  (univ : Finset (Fin 4)).powerset.filter Finset.Nonempty

def intersectionCount (J : Finset (Fin 4)) : ℕ :=
  ((univ : Finset (DNARead 2)).filter
    (fun w => 0 < cnt truthWord w ∧ ∀ j ∈ J, adj j w)).card

theorem intersection_certificate : ∀ J : Finset (Fin 4), J ∈ JSet →
    intersectionCount J = 0 ∨
    (intersectionCount J = 1 ∧ J.card = 2) ∨
    (intersectionCount J = 2 ∧ J.card = 1) := by decide

theorem count_one : (JSet.filter (fun J => intersectionCount J = 1)).card = 4 := by decide
theorem count_two : (JSet.filter (fun J => intersectionCount J = 2)).card = 4 := by decide

theorem mass_intersection (J : Finset (Fin 4)) :
    (∑ w : DNARead 2, if ∀ j ∈ J, adj j w then readLaw S 2 w else 0) =
      (intersectionCount J : ℝ)/4 := by
  classical
  change (∑ w : DNARead 2, if ∀ j ∈ J, adj j w then readLaw (genome truthWord) 2 w else 0) = _
  simp_rw [law_count]
  unfold intersectionCount
  rw [show ((#(univ.filter (fun w : DNARead 2 => 0 < cnt truthWord w ∧
      ∀ j ∈ J, adj j w)) : ℕ) : ℝ) / 4 =
      ∑ w ∈ univ.filter (fun w : DNARead 2 => 0 < cnt truthWord w ∧
        ∀ j ∈ J, adj j w), (1:ℝ)/4 by simp [nsmul_eq_mul]; ring]
  rw [sum_filter]
  apply sum_congr rfl
  intro w _
  have hu := unit_counts w
  by_cases hw : 0 < cnt truthWord w
  · have h : cnt truthWord w = 1 := by omega
    simp [h]
  · have h : cnt truthWord w = 0 := by omega
    simp [h]

/-- The exact union of all competitor support events for any n>=1. -/
theorem exact_failure (n : ℕ) (hn : 0 < n) :
    probability S 2 n (KnownLengthError S 2 n) =
      4*(1/2:ℝ)^n-4*(1/4:ℝ)^n := by
  classical
  rw [support_reduction]
  have he := all_in_union_probability (readLaw S 2) (univ : Finset (Fin 4)) adj n
  simp only [mem_univ,true_and] at he
  rw [he]
  trans (∑ J : JSet, (-1:ℤ)^(J.val.card+1) • ((intersectionCount J.val : ℝ)/4)^n)
  · apply sum_congr rfl
    intro J _
    congr 1
    congr 1
    convert mass_intersection J.val using 1
    apply sum_congr rfl
    intro w _
    by_cases h : ∀ j ∈ J.val, adj j w <;> simp [h]
  · rw [← sum_subtype JSet (fun _ => Iff.rfl)
      (fun J => (-1:ℤ)^(J.card+1) • ((intersectionCount J : ℝ)/4)^n)]
    calc
      _ = ∑ J ∈ JSet, ((if intersectionCount J = 2 then (1/2:ℝ)^n else 0) -
          (if intersectionCount J = 1 then (1/4:ℝ)^n else 0)) := by
        apply sum_congr rfl
        intro J hJ
        rcases intersection_certificate J hJ with hz | ⟨h1,hc⟩ | ⟨h2,hc⟩
        · simp [hz,zero_pow hn.ne']
        · norm_num [h1,hc,zsmul_eq_mul]
        · norm_num [h2,hc,zsmul_eq_mul]
      _ = _ := by
        rw [sum_sub_distrib,← sum_filter,← sum_filter,sum_const,sum_const,count_two,count_one]
        simp [nsmul_eq_mul]


#print axioms exact_failure
end AssemblyP1.CleanACGTExactRisk517
