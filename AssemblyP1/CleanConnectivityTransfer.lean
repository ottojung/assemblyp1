import AssemblyP1.CleanObservedConnectivity

/-! Proof-only transfer of weak connectivity through a dense encoding.
No vertex or word-universe enumeration is added to the executable test. -/
namespace AssemblyP1.CleanConnectivityTransfer
open Finset PopulationReduction
section Generic
variable {E V F W : Type} [DecidableEq E] [DecidableEq F] [Fintype E] [Fintype F]
variable (t h : E → V) (t' h' : F → W) (S : Finset F)
variable (edge : E → F) (vert : V → W)
variable (ht : ∀ e, vert (t e)=t' (edge e)) (hh : ∀ e, vert (h e)=h' (edge e))
variable (he : ∀ f, f∈S ↔ ∃ e,edge e=f) (hv : Function.Injective vert)

include ht hh he in
omit [DecidableEq E] [DecidableEq F] [Fintype F] in
theorem mapPath {P : List E} {u v : V} (p : UPath t h Finset.univ P u v) :
    UPath t' h' S (P.map edge) (vert u) (vert v) := by
  induction p with
  | nil u => exact UPath.nil _
  | fwd f P u v hf hu p ih =>
    exact UPath.fwd _ _ _ _ ((he _).mpr ⟨f,rfl⟩) (by rw [←ht,hu]) (by rwa [←hh])
  | bwd f P u v hf hu p ih =>
    exact UPath.bwd _ _ _ _ ((he _).mpr ⟨f,rfl⟩) (by rw [←hh,hu]) (by rwa [←ht])

include ht hh he hv in
omit [DecidableEq E] [DecidableEq F] [Fintype F] in
theorem liftPath {P : List F} {u v : W} (p : UPath t' h' S P u v) :
    ∀ a b : V, vert a=u → vert b=v → ∃ Q, UPath t h Finset.univ Q a b := by
  induction p with
  | nil u =>
    intro a b ha hb
    have hab : a=b := hv (ha.trans hb.symm)
    subst b
    exact ⟨[], UPath.nil _⟩
  | fwd f P u v hf hu p ih =>
    intro a b ha hb
    obtain ⟨e,heq⟩ := (he f).mp hf
    have hta : t e=a := hv (by rw [ht,heq,hu,ha])
    obtain ⟨Q,hQ⟩ := ih (h e) b (by rw [hh,heq]) hb
    exact ⟨e::Q,UPath.fwd _ _ _ _ (Finset.mem_univ _) hta hQ⟩
  | bwd f P u v hf hu p ih =>
    intro a b ha hb
    obtain ⟨e,heq⟩ := (he f).mp hf
    have hha : h e=a := hv (by rw [hh,heq,hu,ha])
    obtain ⟨Q,hQ⟩ := ih (t e) b (by rw [ht,heq]) hb
    exact ⟨e::Q,UPath.bwd _ _ _ _ (Finset.mem_univ _) hha hQ⟩

include ht hh he hv in
omit [DecidableEq E] [DecidableEq F] [Fintype F] in
theorem weakConn_iff :
    WeakConn t h Finset.univ ↔ WeakConn t' h' S := by
  constructor
  · intro hc u v hu hv'
    obtain ⟨f,hf,hu⟩ := hu
    obtain ⟨g,hg,hv'⟩ := hv'
    obtain ⟨e,rfl⟩ := (he f).mp hf
    obtain ⟨d,rfl⟩ := (he g).mp hg
    rcases hu with hu|hu <;> rcases hv' with hv'|hv'
    · rw [←ht] at hu
      rw [←ht] at hv'
      subst u; subst v
      obtain ⟨P,hP⟩ := hc (t e) (t d) ⟨e,Finset.mem_univ _,Or.inl rfl⟩ ⟨d,Finset.mem_univ _,Or.inl rfl⟩
      exact ⟨P.map edge,mapPath t h t' h' S edge vert ht hh he hP⟩
    · rw [←ht] at hu
      rw [←hh] at hv'
      subst u; subst v
      obtain ⟨P,hP⟩ := hc (t e) (h d) ⟨e,Finset.mem_univ _,Or.inl rfl⟩ ⟨d,Finset.mem_univ _,Or.inr rfl⟩
      exact ⟨P.map edge,mapPath t h t' h' S edge vert ht hh he hP⟩
    · rw [←hh] at hu
      rw [←ht] at hv'
      subst u; subst v
      obtain ⟨P,hP⟩ := hc (h e) (t d) ⟨e,Finset.mem_univ _,Or.inr rfl⟩ ⟨d,Finset.mem_univ _,Or.inl rfl⟩
      exact ⟨P.map edge,mapPath t h t' h' S edge vert ht hh he hP⟩
    · rw [←hh] at hu
      rw [←hh] at hv'
      subst u; subst v
      obtain ⟨P,hP⟩ := hc (h e) (h d) ⟨e,Finset.mem_univ _,Or.inr rfl⟩ ⟨d,Finset.mem_univ _,Or.inr rfl⟩
      exact ⟨P.map edge,mapPath t h t' h' S edge vert ht hh he hP⟩
  · intro hc u v hu hv'
    obtain ⟨e,_,hu⟩ := hu
    obtain ⟨d,_,hv'⟩ := hv'
    have hu' : ∃ f∈S,t' f=vert u ∨ h' f=vert u := by
      refine ⟨edge e,(he _).mpr ⟨e,rfl⟩,?_⟩
      rw [←ht,←hh]
      exact hu.imp (congrArg vert) (congrArg vert)
    have hv'' : ∃ f∈S,t' f=vert v ∨ h' f=vert v := by
      refine ⟨edge d,(he _).mpr ⟨d,rfl⟩,?_⟩
      rw [←ht,←hh]
      exact hv'.imp (congrArg vert) (congrArg vert)
    obtain ⟨P,hP⟩ := hc _ _ hu' hv''
    exact liftPath t h t' h' S edge vert ht hh he hv hP u v rfl rfl
end Generic
open SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open CleanFixedTrie CleanObservedGraph CleanVertexIndex CleanIndexedEuler
open CleanGraphBalance CleanObservedConnectivity

variable {L : ℕ}
noncomputable def vertexLabel (es : List (DNARead L × Entry)) (i : Fin (vertexDictionary es).next) :
    DNARead (L-1) := ((vertexEquiv es).symm i).val

theorem vertexLabel_inj (es : List (DNARead L × Entry)) : Function.Injective (vertexLabel es) := by
  intro i j h
  apply (vertexEquiv es).symm.injective
  exact Subtype.ext h

theorem tail_label (es : List (DNARead L × Entry)) (i : Fin (arcArray es).size) :
    vertexLabel es (atArc es i).tail = winPrefix (atArc es i).word := by
  symm
  apply (tail_eq es ((vertexEquiv es).symm (atArc es i).tail) _ (atArc_mem es i)).mp
  exact ((vertexEquiv es).apply_symm_apply _).symm

theorem head_label (es : List (DNARead L × Entry)) (i : Fin (arcArray es).size) :
    vertexLabel es (atArc es i).head = winSuffix (atArc es i).word := by
  symm
  apply (head_eq es ((vertexEquiv es).symm (atArc es i).head) _ (atArc_mem es i)).mp
  exact ((vertexEquiv es).apply_symm_apply _).symm

theorem word_range (es : List (DNARead L × Entry)) (w : DNARead L) :
    w∈(es.map Prod.fst).toFinset ↔ ∃ i : Fin (arcArray es).size,(atArc es i).word=w := by
  classical
  rw [List.mem_toFinset,←arcWords,List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ha
    let j : Fin (arcArray es).size := ⟨i,by simpa [arcArray] using hi⟩
    refine ⟨j,?_⟩
    have eq : atArc es j=a := by
      change (arcArray es)[j.val] = a
      have hlt : j.val < (arcArray es).toList.length := by simpa using j.isLt
      exact (Array.getElem_toList hlt).symm.trans he
    rw [eq]
  · rintro ⟨i,rfl⟩
    exact ⟨_,atArc_mem es i,rfl⟩

theorem connected_support (es : List (DNARead L × Entry)) (hn : (es.map Prod.fst).Nodup)
    (hL : 0<L) :
    connectedArcs (arcList es)=true ↔ WeakConn winPrefix winSuffix ((es.map Prod.fst).toFinset) := by
  classical
  rw [connected_dense es hn hL]
  exact weakConn_iff _ _ _ _ _ (fun i => (atArc es i).word) (vertexLabel es)
    (tail_label es) (head_label es) (word_range es) (vertexLabel_inj es)

#print axioms connected_support
end AssemblyP1.CleanConnectivityTransfer
