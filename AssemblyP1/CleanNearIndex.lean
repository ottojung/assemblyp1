import AssemblyP1.CleanLocalJunctions
import AssemblyP1.CleanSuffixLiveIndex
import AssemblyP1.CleanNearLengthScan

/-! The actual local candidate index, with only two outstanding
subroutines' correctness assumptions (suffix semantics and minimum
rotation). Every occurrence contributes at most one representative ID;
duplicates are harmless for the minimum and universal tests. -/
namespace AssemblyP1.CleanNearIndex
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open CleanAllLengthsStructure CleanSupportRepresentatives CleanCanonicalRepresentatives
open CleanCircularMatcher CleanLocalJunctions CleanSuffixArrayBuild CleanSuffixLiveIndex
open CleanNearLengthScan CleanCandidateLocalScore CleanNearGuarded CleanNearEnumerator
variable {K E : ℕ}

abbrev MinStart := (L : ℕ) → (D : DNAGenome) → Fin D.len

def MinValid (start : MinStart) : Prop :=
  ∀ (L : ℕ) (D : DNAGenome), 2 ≤ L → L ≤ D.len →
    ∀ r : Fin D.len,readWord (D.window L (start L D))≤ readWord (D.window L r)

def junctionIndices (D : DNAGenome) (nodes : Fin D.len → Fin K)
    (edges : Fin D.len → Fin E) : List ℕ :=
  let out := flags nodes edges
  let inc := flags (fun r => nodes (nextStart D r)) edges
  ((List.finRange D.len).filter (fun r => out[(nodes r).val]! || inc[(nodes r).val]!)).map (fun r => (edges r).val)

theorem junctionIndices_length (D : DNAGenome) (nodes : Fin D.len → Fin K)
    (edges : Fin D.len → Fin E) : (junctionIndices D nodes edges).length≤ D.len := by
  unfold junctionIndices
  rw [List.length_map]
  exact (List.length_filter_le ..).trans_eq List.length_finRange

theorem mem_junctionIndices (D : DNAGenome) (L : ℕ)
    (nodes : Fin D.len → Fin K) (edges : Fin D.len → Fin E)
    (hn : IndexCorrect D (L-1) K nodes) (he : IndexCorrect D L E edges) (i : ℕ) :
    i∈junctionIndices D nodes edges ↔
      ∃ r : Fin D.len,(edges r).val=i ∧
        winPrefix (D.window L r)∈supJunctions L (supportEdges D L) := by
  unfold junctionIndices
  simp only [List.mem_map,List.mem_filter,List.mem_finRange,true_and]
  constructor
  · rintro ⟨r,hr,hi⟩
    exact ⟨r,hi,(junction_at D L nodes edges hn he r).mp hr⟩
  · rintro ⟨r,hi,hr⟩
    exact ⟨r,(junction_at D L nodes edges hn he r).mpr hr,hi⟩

theorem junctionIndices_nil (D : DNAGenome) (L : ℕ)
    (nodes : Fin D.len → Fin K) (edges : Fin D.len → Fin E)
    (hn : IndexCorrect D (L-1) K nodes) (he : IndexCorrect D L E edges) :
    junctionIndices D nodes edges=[] ↔ supJunctions L (supportEdges D L)=∅ := by
  classical
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hvert := (Finset.mem_filter.mp hv).1
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hvert
    obtain ⟨r,hr⟩ := (support_range D L w).mp hw
    have hh : (edges r).val∈junctionIndices D nodes edges :=
      (mem_junctionIndices D L nodes edges hn he _).mpr ⟨r,rfl,by rw [hr,hwv]; exact hv⟩
    simp [h] at hh
  · intro h
    cases heq : junctionIndices D nodes edges with
    | nil => rfl
    | cons i is =>
      have hi : i∈junctionIndices D nodes edges := by rw [heq]; simp
      obtain ⟨r,_,hr⟩ := (mem_junctionIndices D L nodes edges hn he i).mp hi
      simp [h] at hr

def repIndices (start : MinStart) (L : ℕ) (D : DNAGenome)
    (nodes : Fin D.len → Fin K) (edges : Fin D.len → Fin E) : List ℕ :=
  match junctionIndices D nodes edges with
  | [] => [(edges (start L D)).val]
  | xs => xs

theorem repIndices_length (start : MinStart) (L : ℕ) (D : DNAGenome)
    (nodes : Fin D.len → Fin K) (edges : Fin D.len → Fin E) :
    (repIndices start L D nodes edges).length≤ D.len := by
  unfold repIndices
  cases h : junctionIndices D nodes edges with
  | nil => simp; exact D.len_pos
  | cons a as =>
    have hh := junctionIndices_length D nodes edges
    rwa [h] at hh

theorem start_fallback (start : MinStart) (hs : MinValid start) (L : ℕ)
    (D : DNAGenome) (hL : 2≤ L) (hLG : L≤ D.len) :
    D.window L (start L D)=fallback L (supportEdges D L) := by
  apply fallback_unique
  · exact (support_range D L _).mpr ⟨_,rfl⟩
  · intro w hw
    obtain ⟨r,rfl⟩ := (support_range D L w).mp hw
    exact hs L D hL hLG r

theorem repIndices_correct (start : MinStart) (hs : MinValid start)
    (D : DNAGenome) (L : ℕ) (hL : 2≤ L) (hLG : L≤ D.len)
    (nodes : Fin D.len → Fin K) (edges : Fin D.len → Fin E)
    (hn : IndexCorrect D (L-1) K nodes) (he : IndexCorrect D L E edges) :
    IndexValid L D ⟨E,edges,repIndices start L D nodes edges⟩ := by
  refine ⟨he,?_⟩
  intro i
  change i∈repIndices start L D nodes edges ↔ _
  unfold repIndices
  cases h : junctionIndices D nodes edges with
  | nil =>
    have hJ := (junctionIndices_nil D L nodes edges hn he).mp h
    have hNe : (supportEdges D L).Nonempty :=
      ⟨_,(support_range D L _).mpr ⟨start L D,rfl⟩⟩
    rw [family_empty_junction L _ hJ hNe,←start_fallback start hs L D hL hLG]
    simp only [List.mem_singleton,Finset.mem_singleton]
    constructor
    · intro hi
      exact ⟨start L D,hi.symm,rfl⟩
    · rintro ⟨r,hr,hw⟩
      exact hr.symm.trans (congrArg Fin.val ((he r _).mpr hw))
  | cons a as =>
    have hJ : supJunctions L (supportEdges D L)≠∅ := by
      intro hj
      have hz := (junctionIndices_nil D L nodes edges hn he).mpr hj
      rw [h] at hz
      contradiction
    unfold family
    rw [ite_eq_right hJ,RepFamily_eq_filter _ _ hJ]
    change i∈(a::as) ↔ _
    rw [←h,mem_junctionIndices D L nodes edges hn he]
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨r,hr,hj⟩
      exact ⟨r,hr,(support_range D L _).mpr ⟨r,rfl⟩,hj⟩
    · rintro ⟨r,hr,_,hj⟩
      exact ⟨r,hr,hj⟩

def indexer (start : MinStart) : Indexer := fun L D =>
  let xs := circularText D L
  letI : NeZero (2*xs.length+1) := ⟨by omega⟩
  let b := build xs
  let hb := (build_valid xs).1
  letI : NeZero b.live := ⟨Nat.ne_of_gt hb.1.n_pos⟩
  let nodeTable := labels b hb (L-1)
  let edgeTable := labels b hb L
  let nodes := fun r : Fin D.len => nodeTable[(lastAt b hb (r.val+(L-1))).val]!
  let edges := fun r : Fin D.len => edgeTable[(lastAt b hb (r.val+L)).val]!
  ⟨b.live,edges,repIndices start L D nodes edges⟩

def SuffixValid : Prop :=
  ∀ xs : List (Fin 4),
    letI : NeZero (2*xs.length+1) := ⟨by omega⟩
    Semantic (build xs) (build_valid xs).1 xs

theorem indexer_valid (start : MinStart) (hs : MinValid start) (hsem : SuffixValid)
    (L : ℕ) (D : DNAGenome) (hL : 2≤ L) (hLG : L≤ D.len) :
    IndexValid L D (indexer start L D) := by
  let xs := circularText D L
  let : NeZero (2*xs.length+1) := ⟨by omega⟩
  let b := build xs
  let hb := (build_valid xs).1
  let nodes := positions b hb (L-1) D.len
  let edges := positions b hb L D.len
  have hn : IndexCorrect D (L-1) b.live nodes :=
    circular_ids_correct D L (L-1) (by omega) (by omega) b hb (hsem xs)
  have he : IndexCorrect D L b.live edges :=
    circular_ids_correct D L L (by omega) (by omega) b hb (hsem xs)
  exact repIndices_correct start hs D L hL hLG nodes edges hn he

theorem indexer_cap (start : MinStart) (L : ℕ) (D : DNAGenome) :
    (indexer start L D).capacity≤ 2*(D.len+L-1)+1 := by
  unfold indexer
  dsimp only
  simpa only [circularText_len] using (build_valid (circularText D L)).1.1.n_le

theorem indexer_rep_length (start : MinStart) (L : ℕ) (D : DNAGenome) :
    (indexer start L D).representatives.length≤ D.len :=
  repIndices_length _ _ _ _ _

/-- Every actually enumerated near candidate has length > L. -/
theorem nearList_length_gt (L n t : ℕ) (x : Fin (n/3) → DNARead L)
    (D : DNAGenome) (hD : D∈nearList L n t x) : L< D.len := by
  classical
  unfold nearList at hD
  simp only [CleanPlacementScan.nearCandidatesScan_eq] at hD
  split_ifs at hD with hg
  · obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hD
    obtain ⟨w,hw,hwD⟩ := List.mem_filterMap.mp hp
    unfold asGenome at hwD
    split_ifs at hwD with hpos
    have hD' := Option.some.inj hwD
    subst D
    unfold nearCandidates at hw
    obtain ⟨hd,hhd,he⟩ := List.mem_filterMap.mp hw
    have hlen : w.1=hd.1 := by
      cases h : placePair? L hd.1 hd.2 p.1 p.2 with
      | none => simp [h] at he
      | some f =>
        have h' : (⟨hd.1,f⟩ : Σ h : ℕ, Fin h → DNA)=w := by simpa [h] using he
        rw [←h']
    unfold nearPairList at hhd
    obtain ⟨j,hj,hj'⟩ := List.mem_flatMap.mp hhd
    obtain ⟨k,_,hk⟩ := List.mem_map.mp hj'
    have hf := congrArg Prod.fst hk
    change L< w.1
    omega
  · simp at hD

theorem near_indexer_contract (start : MinStart) (hs : MinValid start)
    (hsem : SuffixValid) :
    ∀ L n t (x : Fin (n/3) → DNARead L),2≤ L → 0< n/3 →
      ∀ D∈nearList L n t x,IndexValid L D (indexer start L D) := by
  intro L n t x hL _ D hD
  exact indexer_valid start hs hsem L D hL (nearList_length_gt L n t x D hD).le

#print axioms repIndices_correct
#print axioms indexer_valid
#print axioms indexer_cap
#print axioms near_indexer_contract
end AssemblyP1.CleanNearIndex
