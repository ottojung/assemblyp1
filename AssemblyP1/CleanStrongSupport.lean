import AssemblyP1.CleanStrongConnectivity
import AssemblyP1.CleanConnectivityTransfer
import AssemblyP1.CleanStackSpelling
import AssemblyP1.CleanLocalJunctions

/-! A nonempty strongly connected finite read support is realizable.
The existence proof uses a closed walk covering every edge; this
potentially long witness is erased, never constructed at runtime. -/
namespace AssemblyP1.CleanStrongSupport
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity GenomeSpectrumFibre
open PopulationReduction CleanAllLengthsStructure CleanStackSpelling CleanLocalJunctions
open CleanObservedGraph CleanObservedConnectivity CleanConnectivityTransfer CleanStrongConnectivity
open CleanFixedTrie CleanVertexIndex CleanIndexedEuler CleanDenseAdjacency

section Generic
variable {A V : Type} [DecidableEq A] [DecidableEq V] [Fintype A]
variable (tail head : A → V) (S : Finset A)

omit [DecidableEq A] [DecidableEq V] [Fintype A] in
theorem reach_trail {u v : V} (h : Reachable tail head S u v) :
    ∃ T,TrailEnds tail head T u v ∧ ∀ e∈T,e∈S := by
  induction h with
  | refl => exact ⟨[],TrailEnds.nil _,by simp⟩
  | step e hr he ht hh ih =>
    obtain ⟨T,hT,hS⟩ := ih
    refine ⟨T++[e],?_,?_⟩
    · exact trail_append tail head hT (TrailEnds.cons _ _ _ _ ht (hh ▸ TrailEnds.nil _))
    · intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · exact hS f hf
      · have heq : f=e := by simpa using hf
        exact heq.symm ▸ he

def IncidentS (v : V) : Prop := ∃ e∈S,tail e=v ∨ head e=v

omit [DecidableEq A] [DecidableEq V] [Fintype A] in
theorem covering_walk (root : V)
    (hr : IncidentS tail head S root)
    (hs : ∀ u v, IncidentS tail head S u → IncidentS tail head S v →
      Reachable tail head S u v)
    (xs : List A) (hxs : ∀ e∈xs,e∈S) :
    ∃ T,TrailEnds tail head T root root ∧ (∀ e∈T,e∈S) ∧ (∀ e∈xs,e∈T) := by
  induction xs with
  | nil => exact ⟨[],TrailEnds.nil _,by simp,by simp⟩
  | cons e xs ih =>
    have he := hxs e (by simp)
    obtain ⟨A,hA,hAS⟩ := reach_trail tail head S (hs root (tail e) hr ⟨e,he,Or.inl rfl⟩)
    obtain ⟨B,hB,hBS⟩ := reach_trail tail head S (hs (head e) root ⟨e,he,Or.inr rfl⟩ hr)
    obtain ⟨T,hT,hTS,hcover⟩ := ih (fun f hf => hxs f (List.mem_cons_of_mem _ hf))
    refine ⟨(A++e::B)++T,?_,?_,?_⟩
    · exact trail_append tail head (trail_append tail head hA (TrailEnds.cons _ _ _ _ rfl hB)) hT
    · intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · rcases List.mem_append.mp hf with hf|hf
        · exact hAS f hf
        · rcases List.mem_cons.mp hf with rfl|hf
          · exact he
          · exact hBS f hf
      · exact hTS f hf
    · intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (by simp))))
      · exact List.mem_append.mpr (Or.inr (hcover f hf))
end Generic

theorem realize_strong (L : ℕ) (hL : 0< L) (S : Finset (DNARead L)) (hS : S.Nonempty)
    (hs : ∀ u v, IncidentS winPrefix winSuffix S u → IncidentS winPrefix winSuffix S v →
      Reachable winPrefix winSuffix S u v) :
    ∃ D : DNAGenome,supportEdges D L=S := by
  classical
  obtain ⟨e,he⟩ := hS
  obtain ⟨T,hT,hsup,hcov⟩ := covering_walk winPrefix winSuffix S (winPrefix e)
    ⟨e,he,Or.inl rfl⟩ hs S.toList (by simp)
  have hpos : 0< T.length := List.length_pos_of_mem (hcov e (by simpa))
  refine ⟨spell L T,?_⟩
  have hc := (spell_correct L hL T hpos _ hT).2
  ext w
  rw [mem_supportEdges,hc]
  unfold edgeUse
  rw [List.countP_eq_length_filter,List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨hm,heq⟩ := List.mem_filter.mp hv
    have h := hsup v hm
    simpa using (of_decide_eq_true heq : v=w) ▸ h
  · intro hw
    exact ⟨w,List.mem_filter.mpr ⟨hcov w (by simpa),by simp⟩⟩

section Transfer
variable {A V F W : Type} [DecidableEq A] [DecidableEq V] [DecidableEq F] [DecidableEq W] [Fintype A]
variable (tail head : A → V) (tail' head' : F → W) (S : Finset F)
variable (edge : A → F) (vert : V → W)
variable (ht : ∀ e,vert (tail e)=tail' (edge e)) (hh : ∀ e,vert (head e)=head' (edge e))
variable (he : ∀ w,w∈S ↔ ∃ e,edge e=w) (hv : Function.Injective vert)

include ht hh he in
omit [DecidableEq A] [DecidableEq V] [DecidableEq F] [DecidableEq W] in
theorem mapReach {u v : V} (h : Reachable tail head Finset.univ u v) :
    Reachable tail' head' S (vert u) (vert v) := by
  induction h with
  | refl => exact Reachable.refl _
  | step e hr hm hte hhe ih =>
    exact Reachable.step _ ih ((he _).mpr ⟨e,rfl⟩) (by rw [←ht,hte]) (by rw [←hh,hhe])

include ht hh he hv in
omit [DecidableEq A] [DecidableEq V] [DecidableEq F] [DecidableEq W] in
theorem liftReach {u v : W} (h : Reachable tail' head' S u v) :
    ∀ a : V,vert a=u → ∃ b,vert b=v ∧ Reachable tail head Finset.univ a b := by
  induction h with
  | refl =>
    intro a ha
    exact ⟨a,ha,Reachable.refl _⟩
  | step f hr hf htf hhf ih =>
    intro a ha
    obtain ⟨b,hb,hab⟩ := ih a ha
    obtain ⟨e,heq⟩ := (he f).mp hf
    have hte : tail e=b := hv (by rw [ht,heq,htf,hb])
    exact ⟨head e,by rw [hh,heq,hhf],Reachable.step e hab (Finset.mem_univ _) hte rfl⟩
end Transfer

variable {L : ℕ}

def strongArcs {K : ℕ} (xs : List (Arc L K)) : Bool :=
  let a := xs.toArray
  strongCheck (fun i : Fin a.size => a[i].tail) (fun i : Fin a.size => a[i].head)

theorem strong_dense (es : List (DNARead L × Entry)) (hn : (es.map Prod.fst).Nodup)
    (hL : 0< L) (hne : 0< (arcArray es).size) :
    strongArcs (arcList es)=true ↔
      Strong (fun i => (atArc es i).tail) (fun i => (atArc es i).head) := by
  change strongCheck (fun i => (atArc es i).tail) (fun i => (atArc es i).head)=true ↔ _
  apply strongCheck_iff _ _ hne
  · intro v
    exact row_length_le_four _ v (fun i => (atArc es i).word ⟨L-1,by omega⟩)
      (tail_letter_inj es hn hL)
  · intro v
    exact row_length_le_four _ v (fun i => (atArc es i).word ⟨0,hL⟩)
      (head_letter_inj es hn hL)

theorem dense_realizable (es : List (DNARead L × Entry)) (hL : 0< L)
    (hne : 0< (arcArray es).size)
    (hs : Strong (fun i => (atArc es i).tail) (fun i => (atArc es i).head)) :
    ∃ D : DNAGenome,supportEdges D L=(es.map Prod.fst).toFinset := by
  classical
  let S := (es.map Prod.fst).toFinset
  let t := fun i : Fin (arcArray es).size => (atArc es i).tail
  let h := fun i : Fin (arcArray es).size => (atArc es i).head
  let f := fun i : Fin (arcArray es).size => (atArc es i).word
  let v := vertexLabel es
  have ht (i : Fin (arcArray es).size) : v (t i)=winPrefix (f i) := tail_label es i
  have hh (i : Fin (arcArray es).size) : v (h i)=winSuffix (f i) := head_label es i
  have hS : S.Nonempty := ⟨f ⟨0,hne⟩,(word_range es _).mpr ⟨_,rfl⟩⟩
  apply realize_strong L hL S hS
  intro u w hu hw
  obtain ⟨e,he,hu⟩ := hu
  obtain ⟨d,hd,hw⟩ := hw
  obtain ⟨i,hi⟩ := (word_range es e).mp he
  obtain ⟨j,hj⟩ := (word_range es d).mp hd
  change f i=e at hi
  change f j=d at hj
  have hu' : ∃ a, v a=u ∧ Incident t h a := by
    rcases hu with hu|hu
    · exact ⟨t i,by rw [ht,hi,hu],⟨i,Or.inl rfl⟩⟩
    · exact ⟨h i,by rw [hh,hi,hu],⟨i,Or.inr rfl⟩⟩
  have hw' : ∃ b, v b=w ∧ Incident t h b := by
    rcases hw with hw|hw
    · exact ⟨t j,by rw [ht,hj,hw],⟨j,Or.inl rfl⟩⟩
    · exact ⟨h j,by rw [hh,hj,hw],⟨j,Or.inr rfl⟩⟩
  obtain ⟨a,ha,hai⟩ := hu'
  obtain ⟨b,hb,hbi⟩ := hw'
  rw [←ha,←hb]
  exact mapReach t h winPrefix winSuffix S f v (tail_label es) (head_label es)
    (word_range es) (hs a b hai hbi)

theorem realizable_dense (es : List (DNARead L × Entry)) (D : DNAGenome)
    (hS : (es.map Prod.fst).toFinset=supportEdges D L) :
    Strong (fun i => (atArc es i).tail) (fun i => (atArc es i).head) := by
  classical
  let t := fun i : Fin (arcArray es).size => (atArc es i).tail
  let h := fun i : Fin (arcArray es).size => (atArc es i).head
  let f := fun i : Fin (arcArray es).size => (atArc es i).word
  let v := vertexLabel es
  have ht (i : Fin (arcArray es).size) : v (t i)=winPrefix (f i) := tail_label es i
  have hh (i : Fin (arcArray es).size) : v (h i)=winSuffix (f i) := head_label es i
  have he : (es.map Prod.fst).toFinset=OrientedRigidity.support (L:=L) D.len_pos D.sym := by
    rw [hS]
    ext w
    rw [mem_supportEdges,PopulationReduction.mem_support_iff,readCount_eq_spec]
  intro a b ha hb
  have hnode (i : Fin (vertexDictionary es).next) (hi : Incident t h i) :
      v i∈genomeNodes (L:=L) D.len_pos D.sym := by
    obtain ⟨j,hj⟩ := hi
    have hm := (word_range es (f j)).mpr ⟨j,rfl⟩
    rw [he] at hm
    have hn := mem_nodes_of_mem_support D.len_pos D.sym (f j) hm
    rcases hj with hj|hj
    · rw [←hj,ht]; exact hn.1
    · rw [←hj,hh]; exact hn.2
  have hr := truth_strongly_connected (L:=L) D.len_pos D.sym (v a) (hnode a ha) (v b) (hnode b hb)
  rw [←he] at hr
  obtain ⟨c,hc,hac⟩ := liftReach t h winPrefix winSuffix _ f v (tail_label es) (head_label es)
    (word_range es) (vertexLabel_inj es) hr a rfl
  have hcb := vertexLabel_inj es hc
  rwa [hcb] at hac

theorem strong_support (es : List (DNARead L × Entry)) (hn : (es.map Prod.fst).Nodup)
    (hL : 0< L) (hne : 0< (arcArray es).size) :
    strongArcs (arcList es)=true ↔ ∃ D : DNAGenome,supportEdges D L=(es.map Prod.fst).toFinset := by
  rw [strong_dense es hn hL hne]
  exact ⟨dense_realizable es hL hne,fun ⟨D,hD⟩ => realizable_dense es D hD.symm⟩

#print axioms realize_strong
#print axioms strong_support
end AssemblyP1.CleanStrongSupport
