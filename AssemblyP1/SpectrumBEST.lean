import AssemblyP1.BESTCyclic
import AssemblyP1.LabelledEulerTour
import AssemblyP1.GenomeSpectrumFibre
import AssemblyP1.UnrestrictedRationalRealization

/-! Exact graph-factorial evaluation of the normalized linear spelling
count. The BEST argument is proved internally by the last-exit bijection.
No determinant or Matrix--Tree premise is needed. -/
namespace AssemblyP1.SpectrumBEST
open BESTCyclic BESTCount LabelledEulerTour SpectrumFibreBurnside
open OrientedRigidity ExactReadLikelihood SourceFaithfulIs
open scoped Classical BigOperators
variable {α : Type} [Fintype α] [DecidableEq α]
variable {L : ℕ}

abbrev tail (c : (Fin L → α) → ℕ) : EdgeCopy c → (Fin (L-1) → α) :=
  fun e => winPrefix e.1
abbrev head (c : (Fin L → α) → ℕ) : EdgeCopy c → (Fin (L-1) → α) :=
  fun e => winSuffix e.1

def capacityDegree (c : (Fin L → α) → ℕ) (v : Fin (L-1) → α) : ℕ :=
  ∑ w ∈ Finset.univ.filter (fun w => winPrefix w=v), c w

def balancedCapacity (c : (Fin L → α) → ℕ) : Prop :=
  ∀ v : Fin (L-1) → α, capacityDegree c v =
    ∑ w ∈ Finset.univ.filter (fun w => winSuffix w=v), c w

/-- Directed weighted in-tree count: each individual parallel copy is
a distinct choice. This definition uses actual finite trees. -/
noncomputable def treeCount (c : (Fin L → α) → ℕ) (r : Fin (L-1) → α) : ℕ :=
  Fintype.card (ExitTree (tail c) (head c) (allEdges (EdgeCopy c)) r)

omit [DecidableEq α] in
theorem copy_card (c : (Fin L → α) → ℕ) :
    Fintype.card (EdgeCopy c) = ∑ w, c w := by
  rw [Fintype.card_sigma]
  simp

/-- Counting incident labelled copies is the sum of the edge capacities. -/
theorem incident_card (c : (Fin L → α) → ℕ) (f : (Fin L → α) → (Fin (L-1) → α))
    (v : Fin (L-1) → α) :
    Fintype.card {e : EdgeCopy c // f e.1=v} =
      ∑ w ∈ Finset.univ.filter (fun w => f w=v), c w := by
  let eq : {e : EdgeCopy c // f e.1=v} ≃
      (w : {w : Fin L → α // f w=v}) × Fin (c w.val) :=
    ⟨fun e => ⟨⟨e.val.1,e.property⟩,e.val.2⟩,
      fun x => ⟨⟨x.1.val,x.2⟩,x.1.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr eq,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype _ (by simp) c).symm

theorem degree_eq_capacity (c : (Fin L → α) → ℕ) (v : Fin (L-1) → α) :
    degree (tail c) (allEdges (EdgeCopy c)) v=capacityDegree c v :=
  (degree_eq_card (tail c) v).trans (incident_card c winPrefix v)

theorem balanced_copies (c : (Fin L → α) → ℕ) (hb : balancedCapacity c) :
    BESTLastExit.balanced (tail c) (head c) (allEdges (EdgeCopy c)) := by
  intro v
  change degree (tail c) (allEdges (EdgeCopy c)) v =
    degree (head c) (allEdges (EdgeCopy c)) v
  rw [degree_eq_capacity,degree_eq_card (head c),incident_card c winSuffix]
  exact hb v

/-- Exact factorial/tree evaluation of B at a positive length. The
condition on the root merely states that it is a support vertex. -/
theorem weightedCount_best {G : ℕ} [NeZero G] (c : (Fin L → α) → ℕ)
    (hL : 0<L) (hsum : ∑ w, c w=G) (hbal : balancedCapacity c)
    (r : Fin (L-1) → α) (hr : 0<capacityDegree c r) :
    weightedCount G L c =
      (treeCount c r:ℚ) * (∏ v, ((capacityDegree c v-1).factorial:ℚ)) /
        ∏ w, ((c w).factorial:ℚ) := by
  have hc : Fintype.card (EdgeCopy c)=G := (copy_card c).trans hsum
  have h := normalized_cycle_count (tail c) (head c) hc (balanced_copies c hbal) r
    (by rwa [degree_eq_capacity])
  have he : Fintype.card (Cycle (tail c) (head c) G) = Fintype.card (Tour G L c) :=
    Fintype.card_congr (Equiv.refl _)
  rw [he,tour_count c hL] at h
  simp_rw [degree_eq_capacity] at h
  have h' : (Fintype.card (Fibre G L c):ℚ) * (∏ w, ((c w).factorial:ℚ)) / G =
      (treeCount c r:ℚ) * ∏ v, ((capacityDegree c v-1).factorial:ℚ) := by
    push_cast at h
    exact h
  have hn : (∏ w, ((c w).factorial:ℚ)) ≠ 0 :=
    (Finset.prod_pos (fun w _ => by exact_mod_cast Nat.factorial_pos (c w))).ne'
  have hG : (G:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne G
  unfold weightedCount
  apply (eq_div_iff hn).mpr
  rw [← h']
  ring

/-- Root independence follows from the verified labelled-tour count,
rather than from an external determinant theorem. -/
theorem treeCount_root_independent {G : ℕ} [NeZero G] (c : (Fin L → α) → ℕ)
    (hsum : ∑ w, c w=G) (hb : balancedCapacity c)
    (r s : Fin (L-1) → α) (hr : 0<capacityDegree c r) (hs : 0<capacityDegree c s) :
    treeCount c r=treeCount c s :=
  root_independent_tree_count (tail c) (head c) ((copy_card c).trans hsum)
    (balanced_copies c hb) r s (by rwa [degree_eq_capacity]) (by rwa [degree_eq_capacity])

theorem truth_capacity_balanced (S : Genome α) (L : ℕ) :
    balancedCapacity (readCount S L) := by
  intro v
  exact UnrestrictedRationalRealization.readCount_balanced S L v

/-- Spectrum ray at level k, with the common divisor removed. -/
def rayCapacity (c : (Fin L → α) → ℕ) (k : ℕ) : (Fin L → α) → ℕ :=
  fun w => (c w/spectrumGcd c)*k

omit [DecidableEq α] in
theorem divisor_sums {G : ℕ} (c : (Fin L → α) → ℕ)
    (hsum : ∑ w, c w=G) (g : ℕ) (hg : 0<g) (hd : ∀ w, g ∣ c w) :
    (∑ w, c w/g)=G/g := by
  have he : g*(∑ w, c w/g)=G := by
    rw [Finset.mul_sum,← hsum]
    exact Finset.sum_congr rfl (fun w _ => Nat.mul_div_cancel' (hd w))
  rw [← he,Nat.mul_div_cancel_left _ hg]

omit [DecidableEq α] in
theorem ray_sum {G : ℕ} (c : (Fin L → α) → ℕ) (hG : 0<G) (hsum : ∑ w, c w=G)
    (k : ℕ) :
    ∑ w, rayCapacity c k w = (G/spectrumGcd c)*k := by
  unfold rayCapacity
  rw [← Finset.sum_mul,divisor_sums c hsum _ (spectrumGcd_pos c hG hsum)
    ((dvd_spectrumGcd_iff c).mp dvd_rfl)]

theorem ray_degree {G : ℕ} (c : (Fin L → α) → ℕ) (hG : 0<G) (hsum : ∑ w, c w=G)
    (k : ℕ) (v : Fin (L-1) → α) :
    capacityDegree (rayCapacity c k) v=(capacityDegree c v/spectrumGcd c)*k := by
  let g := spectrumGcd c
  have hg : 0<g := spectrumGcd_pos c hG hsum
  have hd : ∀ w, g ∣ c w := (dvd_spectrumGcd_iff c).mp dvd_rfl
  unfold capacityDegree rayCapacity
  rw [← Finset.sum_mul]
  have he : g*(∑ w ∈ Finset.univ.filter (fun w => winPrefix w=v), c w/g) =
      ∑ w ∈ Finset.univ.filter (fun w => winPrefix w=v), c w := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w _ => Nat.mul_div_cancel' (hd w))
  change (∑ w ∈ Finset.univ.filter (fun w => winPrefix w=v), c w/g)*k =
    ((∑ w ∈ Finset.univ.filter (fun w => winPrefix w=v), c w)/g)*k
  rw [← he,Nat.mul_div_cancel_left _ hg]

theorem ray_balanced {G : ℕ} (c : (Fin L → α) → ℕ) (hG : 0<G) (hsum : ∑ w, c w=G)
    (hb : balancedCapacity c) (k : ℕ) : balancedCapacity (rayCapacity c k) := by
  let g := spectrumGcd c
  have hg : 0<g := spectrumGcd_pos c hG hsum
  have hd : ∀ w, g ∣ c w := (dvd_spectrumGcd_iff c).mp dvd_rfl
  intro v
  rw [ray_degree c hG hsum k v,hb v]
  unfold rayCapacity
  rw [← Finset.sum_mul]
  have he : g*(∑ w ∈ Finset.univ.filter (fun w => winSuffix w=v), c w/g) =
      ∑ w ∈ Finset.univ.filter (fun w => winSuffix w=v), c w := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun w _ => Nat.mul_div_cancel' (hd w))
  change ((∑ w ∈ Finset.univ.filter (fun w => winSuffix w=v), c w)/g)*k =
    (∑ w ∈ Finset.univ.filter (fun w => winSuffix w=v), c w/g)*k
  rw [← he,Nat.mul_div_cancel_left _ hg]

theorem ray_degree_pos {G : ℕ} (c : (Fin L → α) → ℕ) (hG : 0<G) (hsum : ∑ w, c w=G)
    (k : ℕ) (hk : 0<k) (v : Fin (L-1) → α) (hv : 0<capacityDegree c v) :
    0<capacityDegree (rayCapacity c k) v := by
  rw [ray_degree c hG hsum]
  apply Nat.mul_pos _ hk
  have hd : spectrumGcd c ∣ capacityDegree c v := by
    unfold capacityDegree
    exact Finset.dvd_sum (fun w _ => (dvd_spectrumGcd_iff c).mp dvd_rfl w)
  exact Nat.div_pos (Nat.le_of_dvd hv hd) (spectrumGcd_pos c hG hsum)

noncomputable def bestWeight (c : (Fin L → α) → ℕ) (r : Fin (L-1) → α) : ℚ :=
    (treeCount c r:ℚ) * (∏ v, ((capacityDegree c v-1).factorial:ℚ)) /
      ∏ w, ((c w).factorial:ℚ)

theorem levelWeight_best {G : ℕ} (c : (Fin L → α) → ℕ) (hG : 0<G) (hL : 0<L)
    (hsum : ∑ w, c w=G) (hb : balancedCapacity c)
    (r : Fin (L-1) → α) (hr : 0<capacityDegree c r) (k : ℕ) (hk : 0<k) :
    levelWeight G L c k = bestWeight (rayCapacity c k) r := by
  have hg := spectrumGcd_pos c hG hsum
  have hd := spectrumGcd_dvd_length c hsum
  have hm : 0<(G/spectrumGcd c)*k :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hG hd) hg) hk
  unfold levelWeight linearWeight
  rw [dite_eq_left hm]
  let _ : NeZero ((G/spectrumGcd c)*k) := ⟨hm.ne'⟩
  exact weightedCount_best (rayCapacity c k) hL (ray_sum c hG hsum k)
    (ray_balanced c hG hsum hb k) r (ray_degree_pos c hG hsum k hk r hr)

/-- Complete graph-factorial spectrum-fibre enumeration in the actual
genome model. -/
theorem spectrumFibre_best (S : Genome α) (L : ℕ) (hL : 0<L)
    (r : Fin (L-1) → α) (hr : 0<capacityDegree (readCount S L) r) :
    (GenomeSpectrumFibre.spectrumFibreCard S L:ℚ) =
      ∑ k ∈ (spectrumGcd (readCount S L)).divisors,
        (Nat.totient (spectrumGcd (readCount S L)/k):ℚ)/
          ((spectrumGcd (readCount S L)/k:ℕ):ℚ) *
          bestWeight (rayCapacity (readCount S L) k) r := by
  rw [GenomeSpectrumFibre.spectrumFibre_formula]
  apply Finset.sum_congr rfl
  intro k hk
  rw [levelWeight_best (readCount S L) S.len_pos hL (by
    rw [GenomeSpectrumFibre.readCount_eq_spec]
    exact PopulationReduction.spec_sum_total S.len_pos S.sym)
    (truth_capacity_balanced S L) r hr k (Nat.pos_of_mem_divisors hk)]

#print axioms spectrumFibre_best
#print axioms weightedCount_best
#print axioms treeCount_root_independent
end AssemblyP1.SpectrumBEST
