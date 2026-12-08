import AssemblyP1.CleanIntegerFilter
import AssemblyP1.CleanCandidateLocalScore

/-! The candidate's filter scans only its representative cells. An empty
representative list rejects, as does a zero minimum. The implementation
does not scan the ambient space of DNA words. -/
namespace AssemblyP1.CleanLocalFilter
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open CleanCandidateHistogram CleanCandidateLocalScore CleanCandidateFilter
open CleanIntegerArithmetic CleanIntegerFilter CleanFixedTrie
open CleanReadDictionary CleanCircularMatcher CleanDictionaryMatcher
open CleanHistogramScore CleanAllLengthsStructure

def training (e : Cell) : ℕ := (e.payload.map Entry.second).getD 0

def trainingPair (e : Cell) : ℕ × ℕ := (e.count,training e)

def minimumPairs : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p::ps => ps.foldl (fun k q => min k q.2) p.2

theorem fold_min_spec (ps : List (ℕ × ℕ)) (k : ℕ) :
    (ps.foldl (fun k q => min k q.2) k ≤ k) ∧
    (∀ p∈ps,ps.foldl (fun k q => min k q.2) k ≤ p.2) ∧
    (ps.foldl (fun k q => min k q.2) k=k ∨
      ∃ p∈ps,ps.foldl (fun k q => min k q.2) k=p.2) := by
  induction ps generalizing k with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1,h2,h3⟩ := ih (min k p.2)
    refine ⟨h1.trans (min_le_left _ _),?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact h1.trans (min_le_right _ _)
      · exact h2 q hq
    · rcases h3 with h|⟨q,hq,he⟩
      · rcases le_total k p.2 with hk|hp
        · exact Or.inl (h.trans (min_eq_left hk))
        · exact Or.inr ⟨p,by simp,h.trans (min_eq_right hp)⟩
      · exact Or.inr ⟨q,List.mem_cons_of_mem _ hq,he⟩

theorem minimumPairs_spec (ps : List (ℕ × ℕ)) (hne : ps≠[]) :
    (∀ p∈ps, minimumPairs ps≤p.2) ∧
    ∃ p∈ps,minimumPairs ps=p.2 := by
  cases ps with
  | nil => contradiction
  | cons p ps =>
    obtain ⟨h1,h2,h3⟩ := fold_min_spec ps p.2
    constructor
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact h1
      · exact h2 q hq
    · rcases h3 with h|⟨q,hq,he⟩
      · exact ⟨p,by simp,h⟩
      · exact ⟨q,List.mem_cons_of_mem _ hq,he⟩

local instance (n h k : ℕ) : Decidable (lengthInterval n h k) :=
  inferInstanceAs (Decidable (_ ∧ _))

def passesPairs (n h : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  let k := minimumPairs ps
  decide (0<k ∧ lengthInterval n h k) &&
    ps.all (fun p => decide (within n h p.1 p.2 k))

theorem minimumPairs_eq {L : ℕ} (R : Finset (DNARead L))
    (a c : DNARead L → ℕ) (ps : List (ℕ × ℕ))
    (hmem : ∀ p, p∈ps ↔ ∃ w∈R,p=(a w,c w)) :
    minimumPairs ps=minPositiveCount R c := by
  classical
  by_cases hR : R.Nonempty
  · have hps : ps≠[] := by
      obtain ⟨w,hw⟩ := hR
      intro hz
      have h := (hmem (a w,c w)).mpr ⟨w,hw,rfl⟩
      simp [hz] at h
    obtain ⟨hlo,p,hp,he⟩ := minimumPairs_spec ps hps
    obtain ⟨w,hw,hw'⟩ := (hmem p).mp hp
    unfold minPositiveCount
    rw [dite_eq_left hR]
    apply le_antisymm
    · apply Finset.le_min'
      intro v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      exact hlo _ ((hmem _).mpr ⟨u,hu,rfl⟩)
    · rw [he,hw']
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨w,hw,rfl⟩)
  · have hps : ps=[] := by
      cases ps with
      | nil => rfl
      | cons p ps =>
        obtain ⟨w,hw,_⟩ := (hmem p).mp (by simp)
        exact (hR ⟨w,hw⟩).elim
    simp [hps,minimumPairs,minPositiveCount,hR]

theorem passesPairs_iff {L : ℕ} (n h : ℕ) (R : Finset (DNARead L))
    (a c : DNARead L → ℕ) (ps : List (ℕ × ℕ))
    (hmem : ∀ p, p∈ps ↔ ∃ w∈R,p=(a w,c w)) :
    passesPairs n h ps=true ↔ integerPasses L n h R a c := by
  classical
  unfold passesPairs integerPasses
  dsimp only
  rw [minimumPairs_eq R a c ps hmem]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨hk,hl⟩,ha⟩
    refine ⟨hk,hl,?_⟩
    intro w hw
    exact ha (a w,c w) ((hmem _).mpr ⟨w,hw,rfl⟩)
  · rintro ⟨hk,hl,ha⟩
    refine ⟨⟨hk,hl⟩,?_⟩
    intro p hp
    obtain ⟨w,hw,rfl⟩ := (hmem p).mp hp
    exact ha w hw

def representativePairs (cells : Array Cell) (indices : List ℕ) : List (ℕ × ℕ) :=
  indices.map (fun i => trainingPair cells[i]!)

/-- The index list covers exactly the representative types. It can be
emitted by a support graph traversal; duplicates do not affect this filter. -/
theorem representativePairs_mem (D : DNAGenome) (L K : ℕ) (hL : 0<L)
    (ids : Fin D.len → Fin K) (hids : IndexCorrect D L K ids)
    {a b c : ℕ} (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (R : Finset (DNARead L))
    (indices : List ℕ)
    (hR : R⊆supportEdges D L)
    (hindex : ∀ i, i∈indices ↔ ∃ r : Fin D.len,(ids r).val=i ∧ D.window L r∈R) :
    ∀ p, p∈representativePairs (localCells D L K ids (fromDictionary (build (sampleRecords x y z)))) indices ↔
      ∃ w∈R,p=(readCount D L w,CleanHistogramScore.multiplicity y w) := by
  classical
  have hat (r : Fin D.len) :
      trainingPair ((localCells D L K ids (fromDictionary (build (sampleRecords x y z))))[(ids r).val]!) =
      (readCount D L (D.window L r),CleanHistogramScore.multiplicity y (D.window L r)) := by
    unfold trainingPair training
    rw [local_count D L K hL ids hids _ (sampleRecords_uniform x y z) r,
      local_payload D L K hL ids hids _ (sampleRecords_uniform x y z) r]
    congr 1
    exact second_counts x y z (D.window L r)
  intro p
  unfold representativePairs
  rw [List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨r,hr,hmem⟩ := (hindex i).mp hi
    rw [←hr,hat]
    exact ⟨_,hmem,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨r,hr⟩ := Finset.card_pos.mp ((mem_supportEdges D L w).mp (hR hw))
    have he := (Finset.mem_filter.mp hr).2
    refine ⟨(ids r).val,(hindex _).mpr ⟨r,rfl,he ▸ hw⟩,?_⟩
    rw [hat,he]

theorem local_filter (D : DNAGenome) (L K : ℕ) (hL : 0<L)
    (ids : Fin D.len → Fin K) (hids : IndexCorrect D L K ids)
    {a b c : ℕ} (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) (R : Finset (DNARead L))
    (indices : List ℕ)
    (hR : R⊆supportEdges D L)
    (hindex : ∀ i, i∈indices ↔ ∃ r : Fin D.len,(ids r).val=i ∧ D.window L r∈R) :
    passesPairs b D.len
      (representativePairs (localCells D L K ids (fromDictionary (build (sampleRecords x y z)))) indices)=true ↔
      integerPasses L b D.len R (readCount D L) (CleanHistogramScore.multiplicity y) :=
  passesPairs_iff b D.len R _ _ _ (representativePairs_mem D L K hL ids hids x y z R indices hR hindex)

#print axioms minimumPairs_spec
#print axioms passesPairs_iff
#print axioms representativePairs_mem
#print axioms local_filter
end AssemblyP1.CleanLocalFilter
