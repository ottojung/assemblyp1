import AssemblyP1.PhysicalOrbitGraph

/-! Multiplicities of an indexed cyclic signed walk, without assuming
that the walk is edge-simple. -/
namespace AssemblyP1.PhysicalWalkFlow
open BidirectedEulerian BidirectedEulerian.SignedBiGraph BidirectedWeightedEuler
open PhysicalUnitOverlap
open ResearchQuestions SourceFaithfulIs
open scoped Classical BigOperators

variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def usage {n : ℕ} (p : Fin n → Half E) (e : E) : ℕ :=
  ∑ i, if (p i).1=e then 1 else 0

omit [Fintype E] in
theorem usage_count {n : ℕ} (p : Fin n → Half E) (e : E) :
    usage p e = (Finset.univ.filter fun i => (p i).1=e).card := by
  rw [usage,Finset.card_filter]

theorem usage_weighted_sum {n : ℕ} {M : Type} [AddCommMonoid M]
    (p : Fin n → Half E) (g : E → M) :
    ∑ e, usage p e • g e = ∑ i, g (p i).1 := by
  rw [← Finset.sum_fiberwise Finset.univ (fun i => (p i).1) (fun i => g (p i).1)]
  apply Finset.sum_congr rfl
  intro e _
  rw [usage_count,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem usage_sum {n : ℕ} (p : Fin n → Half E) : ∑ e,usage p e=n := by
  simpa using usage_weighted_sum p (fun _ => (1:ℕ))

theorem usage_balanced {n : ℕ} (G : SignedBiGraph V E) (p : Fin n → Half E)
    (h : ∀ i,G.ValidStep (p i) (p (finRotate n i))) : WeightedBalanced G (usage p) := by
  intro v
  simp_rw [← nsmul_eq_mul]
  rw [usage_weighted_sum]
  have he (i : Fin n) := G.signIndic_cancel (h i) v
  have hs : ∑ i : Fin n, (G.signIndic (flip (p i)) v +
      G.signIndic (p (finRotate n i)) v) = 0 := by simp_rw [he]; simp
  rw [Finset.sum_add_distrib,Equiv.sum_comp (finRotate n) (fun i => G.signIndic (p i) v)] at hs
  simp_rw [G.edgeImb_fst,Finset.sum_add_distrib]
  linarith

theorem usage_visits {n L : ℕ} (G : SignedBiGraph (DNARead L) E)
    (p : Fin n → Half E) (h : ∀ i,G.ValidStep (p i) (p (finRotate n i)))
    (v : DNARead L) :
    visitVector G (usage p) v = ∑ i, if G.halfVtx (p i)=v then 1 else 0 := by
  unfold visitVector
  change (∑ e, usage p e • posEdgeCount G e v) = _
  rw [usage_weighted_sum]
  simp_rw [posEdge_as_half,Finset.sum_add_distrib,seam_half_count G _ _ (h _) v]
  rw [Equiv.sum_comp (finRotate n) (fun i => negHalfCount G (p i) v),
    ← Finset.sum_add_distrib]
  simp_rw [half_pair]

theorem usage_connected {n : ℕ} (hn : 0<n) (G : SignedBiGraph V E)
    (p : Fin n → Half E) (h : ∀ i,G.ValidStep (p i) (p (finRotate n i))) :
    G.SupportConnected (positiveEdges (usage p)) := by
  let hs := List.ofFn p
  have hne : hs ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp [hs] at hl
    omega
  have hchain : hs.IsChain G.ValidStep := by
    apply List.isChain_ofFn.mpr
    intro i hi
    have he : finRotate n (⟨i,by omega⟩ : Fin n) = ⟨i+1,hi⟩ := by
      apply Fin.ext
      rw [finRotate_apply,Fin.val_add]
      change (i+1%n)%n=i+1
      rw [Nat.add_mod_mod,Nat.mod_eq_of_lt hi]
    simpa only [he] using h ⟨i,by omega⟩
  have hUeq : usedEdges hs = positiveEdges (usage p) := by
    ext e
    simp only [usedEdges,List.mem_toFinset,List.mem_map,hs,List.mem_ofFn,
      positiveEdges,Finset.mem_filter,Finset.mem_univ,true_and,usage_count,Finset.card_pos,
      Finset.Nonempty,Finset.mem_filter]
    constructor
    · rintro ⟨a,⟨i,rfl⟩,he⟩
      exact ⟨i,he⟩
    · rintro ⟨i,he⟩
      exact ⟨p i,⟨i,rfl⟩,he⟩
  rw [← hUeq]
  intro u hu v hv
  obtain ⟨a,l,he⟩ := List.exists_cons_of_ne_nil hne
  rw [he] at hu hv hchain ⊢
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

#print axioms usage_connected
#print axioms usage_balanced
#print axioms usage_visits
end AssemblyP1.PhysicalWalkFlow
