import AssemblyP1.CleanSuffixBatch
import AssemblyP1.CleanCanonicalRepresentatives

/-! Candidate-local junction detection using only integer window IDs.
A bucket is scanned once, not once for each occurrence. Duplicate
occurrences do not increase the number of distinct edge types. -/
namespace AssemblyP1.CleanLocalJunctions
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open CleanSuffixBatch CleanAllLengthsStructure CleanSupportRepresentatives CleanCanonicalRepresentatives
variable {G K E : ℕ}

/-- Does the row contain two different edge IDs? -/
def varies (edge : Fin G → Fin E) : List (Fin G) → Bool
  | [] => false
  | r::rs => rs.any (fun s => edge s != edge r)

theorem varies_iff (edge : Fin G → Fin E) (rs : List (Fin G)) :
    varies edge rs=true ↔ ∃ r∈rs,∃ s∈rs,edge r≠edge s := by
  cases rs with
  | nil => simp [varies]
  | cons r rs =>
    simp only [varies,List.any_eq_true, bne_iff_ne, List.mem_cons]
    constructor
    · rintro ⟨s,hs,hne⟩
      exact ⟨s,Or.inr hs,r,Or.inl rfl,hne⟩
    · rintro ⟨u,hu,v,hv,hne⟩
      by_cases hur : edge u=edge r
      · have hvne : edge v≠edge r := by
          intro he
          exact hne (hur.trans he.symm)
        rcases hv with h|h
        · subst v; contradiction
        · exact ⟨v,h,hvne⟩
      · rcases hu with h|h
        · subst u; contradiction
        · exact ⟨u,h,hur⟩

/-- Build buckets and evaluate each row once. -/
def flags (node : Fin G → Fin K) (edge : Fin G → Fin E) : Array Bool :=
  (buckets (fun r => (node r).val) K).map (varies edge)

theorem flags_at (node : Fin G → Fin K) (edge : Fin G → Fin E) (v : Fin K) :
    (flags node edge)[v.val]! = true ↔
      ∃ r, node r=v ∧ ∃ s,node s=v ∧ edge r≠edge s := by
  have hi : v.val < (buckets (fun r => (node r).val) K).size := by
    simp only [buckets_size]; omega
  unfold flags
  rw [getElem!_pos _ _ (by simpa only [Array.size_map] using hi),Array.getElem_map]
  rw [←getElem!_pos (buckets (fun r => (node r).val) K) v.val hi,varies_iff]
  simp only [mem_bucket _ K _ v.isLt.le,Fin.val_inj]

def nextStart (D : DNAGenome) (r : Fin D.len) : Fin D.len :=
  ⟨(r.val+1)%D.len,Nat.mod_lt _ D.len_pos⟩

theorem nextStart_surj (D : DNAGenome) : Function.Surjective (nextStart D) := by
  intro r
  by_cases h : r.val=0
  · refine ⟨⟨D.len-1,by have := D.len_pos; omega⟩,Fin.ext ?_⟩
    change (D.len-1+1)%D.len=r.val
    rw [show D.len-1+1=D.len by have := D.len_pos; omega,Nat.mod_self,h]
  · refine ⟨⟨r.val-1,by have := r.isLt; omega⟩,Fin.ext ?_⟩
    change (r.val-1+1)%D.len=r.val
    rw [show r.val-1+1=r.val by omega,Nat.mod_eq_of_lt r.isLt]

theorem prefix_window (D : DNAGenome) (L : ℕ) (r : Fin D.len) :
    winPrefix (D.window L r)=D.window (L-1) r := rfl

theorem suffix_window (D : DNAGenome) (L : ℕ) (r : Fin D.len) :
    winSuffix (D.window L r)=D.window (L-1) (nextStart D r) := by
  funext k
  unfold winSuffix Genome.window Genome.cycl nextStart
  congr 1
  apply Fin.ext
  simp only
  rw [Nat.mod_add_mod]
  congr 1
  omega

theorem support_range (D : DNAGenome) (L : ℕ) (w : DNARead L) :
    w∈supportEdges D L ↔ ∃ r : Fin D.len,D.window L r=w := by
  classical
  rw [mem_supportEdges]
  unfold readCount
  rw [Finset.card_pos]
  simp only [Finset.Nonempty,Finset.mem_filter,Finset.mem_univ,true_and]

theorem card_ne_one_iff {A : Type} [DecidableEq A] (S : Finset A) (h : S.Nonempty) :
    S.card≠1 ↔ ∃ a∈S,∃ b∈S,a≠b := by
  constructor
  · intro hn
    obtain ⟨a,ha⟩ := h
    by_contra hh
    push Not at hh
    have hs : S={a} := by
      ext b
      simp only [Finset.mem_singleton]
      exact ⟨fun hb => (hh a ha b hb).symm,fun he => he.symm ▸ ha⟩
    exact hn (by simp [hs])
  · rintro ⟨a,ha,b,hb,hne⟩ hc
    obtain ⟨c,hc'⟩ := Finset.card_eq_one.mp hc
    rw [hc',Finset.mem_singleton] at ha hb
    exact hne (ha.trans hb.symm)

/-- Candidate graph is represented by occurrences, with two ID
functions certifying equal length-L and length-(L-1) words. -/
def junctionFlags (D : DNAGenome) (nodes : Fin D.len → Fin K)
    (edges : Fin D.len → Fin E) : Fin K → Bool :=
  let out := flags nodes edges
  let inc := flags (fun r => nodes (nextStart D r)) edges
  fun v => out[v.val]! || inc[v.val]!

theorem junction_at (D : DNAGenome) (L : ℕ)
    (nodes : Fin D.len → Fin K) (edges : Fin D.len → Fin E)
    (hn : ∀ r s,nodes r=nodes s ↔ D.window (L-1) r=D.window (L-1) s)
    (he : ∀ r s,edges r=edges s ↔ D.window L r=D.window L s)
    (r : Fin D.len) :
    junctionFlags D nodes edges (nodes r)=true ↔
      winPrefix (D.window L r)∈supJunctions L (supportEdges D L) := by
  classical
  let S := supportEdges D L
  let v := winPrefix (D.window L r)
  have hwr : D.window L r∈S := (support_range D L _).mpr ⟨r,rfl⟩
  have hv : v∈supVerts L S := Finset.mem_image.mpr ⟨_,hwr,rfl⟩
  have hout : (S.filter (fun w => winPrefix w=v)).Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨hwr,rfl⟩⟩
  obtain ⟨q,hq⟩ := nextStart_surj D r
  have hqin : winSuffix (D.window L q)=v := by rw [suffix_window,hq]; rfl
  have hin : (S.filter (fun w => winSuffix w=v)).Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨(support_range D L _).mpr ⟨q,rfl⟩,hqin⟩⟩
  unfold junctionFlags
  rw [Bool.or_eq_true,flags_at,flags_at]
  change _ ↔ v∈supJunctions L S
  unfold supJunctions
  rw [Finset.mem_filter]
  simp only [hv,true_and,supOutDeg,supInDeg,card_ne_one_iff _ hout,card_ne_one_iff _ hin]
  constructor
  · rintro (⟨a,ha,b,hb,hab⟩|⟨a,ha,b,hb,hab⟩)
    · left
      refine ⟨D.window L a,Finset.mem_filter.mpr ⟨(support_range D L _).mpr ⟨a,rfl⟩,?_⟩,
        D.window L b,Finset.mem_filter.mpr ⟨(support_range D L _).mpr ⟨b,rfl⟩,?_⟩,?_⟩
      · exact (hn a r).mp ha
      · exact (hn b r).mp hb
      · exact fun h => hab ((he a b).mpr h)
    · right
      refine ⟨D.window L a,Finset.mem_filter.mpr ⟨(support_range D L _).mpr ⟨a,rfl⟩,?_⟩,
        D.window L b,Finset.mem_filter.mpr ⟨(support_range D L _).mpr ⟨b,rfl⟩,?_⟩,?_⟩
      · rw [suffix_window]; exact (hn _ r).mp ha
      · rw [suffix_window]; exact (hn _ r).mp hb
      · exact fun h => hab ((he a b).mpr h)
  · rintro (⟨a,ha,b,hb,hab⟩|⟨a,ha,b,hb,hab⟩)
    · left
      obtain ⟨ha1,ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb1,hb2⟩ := Finset.mem_filter.mp hb
      obtain ⟨u,rfl⟩ := (support_range D L a).mp ha1
      obtain ⟨w,rfl⟩ := (support_range D L b).mp hb1
      exact ⟨u,(hn u r).mpr ha2,w,(hn w r).mpr hb2,fun h => hab ((he u w).mp h)⟩
    · right
      obtain ⟨ha1,ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb1,hb2⟩ := Finset.mem_filter.mp hb
      obtain ⟨u,rfl⟩ := (support_range D L a).mp ha1
      obtain ⟨w,rfl⟩ := (support_range D L b).mp hb1
      rw [suffix_window] at ha2 hb2
      exact ⟨u,(hn _ r).mpr ha2,w,(hn _ r).mpr hb2,fun h => hab ((he u w).mp h)⟩

#print axioms varies_iff
#print axioms flags_at
#print axioms junction_at
end AssemblyP1.CleanLocalJunctions
