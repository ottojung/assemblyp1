import AssemblyP1.BidirectedEulerianSplice

/-! A balanced integral physical-edge flow has a single signed circular
tour exactly when its positive support is nonempty and connected. Distinct
copies of an edge and both incidences of a loop are retained. -/
namespace AssemblyP1.BidirectedWeightedEuler

open BidirectedEulerian BidirectedEulerian.SignedBiGraph
open scoped BigOperators Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Distinguish every integral copy, including parallel edges. -/
abbrev Copy (f : E → ℕ) := Σ e : E, Fin (f e)

def copies (G : SignedBiGraph V E) (f : E → ℕ) : SignedBiGraph V (Copy f) :=
  ⟨fun e b => G.endVtx e.1 b, fun e b => G.endSgn e.1 b⟩

def positiveEdges (f : E → ℕ) : Finset E := Finset.univ.filter (fun e => 0 < f e)

def WeightedBalanced (G : SignedBiGraph V E) (f : E → ℕ) : Prop :=
  ∀ v, ∑ e, (f e : ℤ) * G.edgeImb e v = 0

omit [Fintype V] [DecidableEq E] in
theorem copy_balance_iff (G : SignedBiGraph V E) (f : E → ℕ) :
    (copies G f).Balanced Finset.univ ↔ WeightedBalanced G f := by
  have he (v : V) : (copies G f).setImb Finset.univ v = ∑ e, (f e:ℤ)*G.edgeImb e v := by
    unfold SignedBiGraph.setImb
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro e _
    change (∑ _i : Fin (f e), G.edgeImb e v) = _
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold SignedBiGraph.Balanced WeightedBalanced
  simp_rw [he]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem copy_support_iff (G : SignedBiGraph V E) (f : E → ℕ) (v : V) :
    v ∈ (copies G f).support Finset.univ ↔ v ∈ G.support (positiveEdges f) := by
  change (∃ e : Copy f, e ∈ Finset.univ ∧ (copies G f).Incident e v) ↔
    ∃ e ∈ positiveEdges f, G.Incident e v
  constructor
  · rintro ⟨⟨e,i⟩,_,he⟩
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_of_lt i.isLt⟩,he⟩
  · rintro ⟨e,he,hv⟩
    exact ⟨⟨e,⟨0,(Finset.mem_filter.mp he).2⟩⟩,Finset.mem_univ _,hv⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem copy_adj_iff (G : SignedBiGraph V E) (f : E → ℕ) (u v : V) :
    (copies G f).Adj Finset.univ u v ↔ G.Adj (positiveEdges f) u v := by
  constructor
  · rintro ⟨⟨e,i⟩,_,he⟩
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_lt_of_lt i.isLt⟩,he⟩
  · rintro ⟨e,he,hv⟩
    exact ⟨⟨e,⟨0,(Finset.mem_filter.mp he).2⟩⟩,Finset.mem_univ _,hv⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem copy_conn_iff (G : SignedBiGraph V E) (f : E → ℕ) :
    (copies G f).SupportConnected Finset.univ ↔ G.SupportConnected (positiveEdges f) := by
  unfold SignedBiGraph.SupportConnected
  simp_rw [copy_support_iff G f]
  have he : (copies G f).Adj Finset.univ = G.Adj (positiveEdges f) := by
    funext u v
    exact propext (copy_adj_iff G f u v)
  rw [he]

omit [DecidableEq E] in
theorem copy_card (f : E → ℕ) : Fintype.card (Copy f) = ∑ e, f e := by
  rw [Fintype.card_sigma]
  simp

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The connectedness of a signed trail does not rely on balance. -/
theorem chain_reaches (G : SignedBiGraph V E) (U : Finset E)
    (a : Half E) (l : List (Half E)) (hc : (a::l).IsChain G.ValidStep)
    (hU : ∀ h ∈ a::l, h.1 ∈ U) (v : V)
    (hv : ∃ h ∈ a::l, G.halfVtx h=v ∨ G.halfVtx (flip h)=v) :
    Relation.ReflTransGen (G.Adj U) (G.halfVtx a) v := by
  have hstep : G.Adj U (G.halfVtx a) (G.halfVtx (flip a)) := by
    refine ⟨a.1,hU a (List.mem_cons_self),?_⟩
    obtain ⟨e,b⟩ := a
    cases b <;> simp [SignedBiGraph.halfVtx]
  induction l generalizing a with
  | nil =>
    obtain ⟨h,hm,hv⟩ := hv
    have he : h=a := by simpa using hm
    subst h
    rcases hv with hv | hv
    · rw [← hv]
    · rw [← hv]; exact Relation.ReflTransGen.single hstep
  | cons b l ih =>
    obtain ⟨h,hm,hv⟩ := hv
    rcases List.mem_cons.mp hm with rfl | hm
    · rcases hv with hv | hv
      · rw [← hv]
      · rw [← hv]; exact Relation.ReflTransGen.single hstep
    · obtain ⟨hab,hc'⟩ := List.isChain_cons_cons.mp hc
      have hreach := ih b hc' (fun h hh => hU h (List.mem_cons_of_mem a hh))
        ⟨h,hm,hv⟩ (by
          refine ⟨b.1,hU b (by simp),?_⟩
          obtain ⟨e,sgn⟩ := b
          cases sgn <;> simp [SignedBiGraph.halfVtx])
      have ha : Relation.ReflTransGen (G.Adj U) (G.halfVtx a) (G.halfVtx b) := by
        rw [hab.1]
        exact Relation.ReflTransGen.single hstep
      exact ha.trans hreach

theorem connected_of_tour (G : SignedBiGraph V E) (U : Finset E)
    (hs : List (Half E)) (h : G.IsEulerTrailOn U hs) :
    G.SupportConnected U := by
  classical
  have hchain := G.isClosedTrail_chain h.1
  have he := h.2
  subst U
  intro u hu v hv
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil h.1.1
  have hU (e : Half E) (he : e ∈ a::l) : e.1 ∈ usedEdges (a::l) :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
  have hu' := chain_reaches G _ a l hchain hU u ((G.support_usedEdges_iff _ _).mp hu)
  have hv' := chain_reaches G _ a l hchain hU v ((G.support_usedEdges_iff _ _).mp hv)
  have hsymm {x y : V} (hxy : G.Adj (usedEdges (a::l)) x y) :
      G.Adj (usedEdges (a::l)) y x := by
    obtain ⟨e,he,hxy⟩ := hxy
    exact ⟨e,he,hxy.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)⟩
  have hrev (x y : V) (hxy : Relation.ReflTransGen (G.Adj (usedEdges (a::l))) x y) :
      Relation.ReflTransGen (G.Adj (usedEdges (a::l))) y x := by
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih => exact (Relation.ReflTransGen.single (hsymm hxy)).trans ih
  exact (hrev _ _ hu').trans hv'

/-- Integral balanced connected support suffices for a single closed
signed tour that traverses every prescribed edge copy. -/
theorem integral_flow_tour (G : SignedBiGraph V E) (f : E → ℕ)
    (hn : 0 < ∑ e, f e) (hb : WeightedBalanced G f)
    (hc : G.SupportConnected (positiveEdges f)) :
    ∃ hs : List (Half (Copy f)), (copies G f).IsEulerTrailOn Finset.univ hs := by
  apply eulerianSufficient V (Copy f) (copies G f)
  · rwa [copy_card]
  · exact (copy_balance_iff G f).mpr hb
  · exact (copy_conn_iff G f).mpr hc

/-- Any realized flow has zero weighted imbalance. -/
theorem balanced_of_integral_tour (G : SignedBiGraph V E) (f : E → ℕ)
    (hs : List (Half (Copy f))) (h : (copies G f).IsEulerTrailOn Finset.univ hs) :
    WeightedBalanced G f :=
  (copy_balance_iff G f).mp ((copies G f).balanced_of_isEulerTrailOn _ hs h)

/-- Exact necessary and sufficient integral-flow realization condition. -/
theorem integral_flow_tour_iff (G : SignedBiGraph V E) (f : E → ℕ) :
    (∃ hs : List (Half (Copy f)), (copies G f).IsEulerTrailOn Finset.univ hs) ↔
      0 < ∑ e, f e ∧ WeightedBalanced G f ∧ G.SupportConnected (positiveEdges f) := by
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨?_,balanced_of_integral_tour G f hs h,
      (copy_conn_iff G f).mp (connected_of_tour (copies G f) _ hs h)⟩
    have hne : 0 < Fintype.card (Copy f) := by
      obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil h.1.1
      exact Fintype.card_pos_iff.mpr ⟨a.1⟩
    rwa [copy_card] at hne
  · rintro ⟨hn,hb,hc⟩
    exact integral_flow_tour G f hn hb hc

#print axioms integral_flow_tour_iff
#print axioms integral_flow_tour
#print axioms balanced_of_integral_tour
end AssemblyP1.BidirectedWeightedEuler
