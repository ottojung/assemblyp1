import AssemblyP1.CleanAnchorCount
import AssemblyP1.ResearchQuestions

/-!
# Near-full clean candidate generation

Two length-L reads whose relative displacement lies in [G-L,L]
cover the entire circle of length G. This is the concrete reconstruction
step in the near generator of issue #506, not a mere existence oracle.
-/
namespace AssemblyP1.CleanNearPair
open SourceFaithfulIs ResearchQuestions CleanAnchorCount
open scoped Classical

variable {α : Type} [DecidableEq α]

/-- Relative displacement d from a circular start. -/
def advance {G : ℕ} (hG : 0<G) (a d : Fin G) : Fin G :=
  ⟨(a.val+d.val)%G, Nat.mod_lt _ hG⟩

theorem advance_injective {G : ℕ} (hG : 0<G) (a : Fin G) :
    Function.Injective (advance hG a) := by
  intro x y h
  have he := congrArg Fin.val h
  change (a.val+x.val)%G=(a.val+y.val)%G at he
  have hx : ((a.val+x.val)%G+(G-a.val))%G=x.val := by
    rw [Nat.mod_add_mod]
    have he : a.val+x.val+(G-a.val)=x.val+G := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt x.isLt]
  have hy : ((a.val+y.val)%G+(G-a.val))%G=y.val := by
    rw [Nat.mod_add_mod]
    have he : a.val+y.val+(G-a.val)=y.val+G := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt y.isLt]
  apply Fin.ext
  rw [←hx,←hy,he]

/-- The concrete spelling made from two covering reads. The first read
supplies positions below L, the second read supplies the remaining
positions. The consistency test against both full circular reads is
separate and rejects conflicting placements. -/
def placePair (L G d : ℕ) (hd : d≤L) (hcover : G≤d+L)
    (u v : Fin L → α) : Fin G → α :=
  fun i =>
    if hi : i.val < L then u ⟨i.val,hi⟩
    else v ⟨i.val-d,by omega⟩

/-- When d is a covering displacement of genuine reads, this concrete
spelling is the corresponding rotation of the generating genome. -/
theorem placePair_eq_shifted (S : Genome α) (L : ℕ) (a d : Fin S.len)
    (hd : d.val≤L) (hcover : S.len≤d.val+L) :
    placePair L S.len d.val hd hcover
        (S.window L a) (S.window L (advance S.len_pos a d)) =
      shifted S.len_pos a S.sym := by
  funext i
  unfold placePair
  split_ifs with hi
  · unfold Genome.window Genome.cycl shifted
    congr 1
    apply Fin.ext
    exact Nat.add_comm _ _ ▸ rfl
  · unfold Genome.window Genome.cycl shifted advance
    congr 1
    apply Fin.ext
    change ((a.val+d.val)%S.len+(i.val-d.val))%S.len =
      (i.val+a.val)%S.len
    rw [Nat.mod_add_mod]
    congr 1
    omega

/-- The candidate word actually contains the first and second reads at
the enumerated starts, so the circular consistency checks accept it. -/
theorem genuine_pair_candidate (S : Genome α) (L : ℕ) (a d : Fin S.len)
    (hd : d.val≤L) (hcover : S.len≤d.val+L) :
    let D : Genome α :=
      ⟨S.len,S.len_pos, placePair L S.len d.val hd hcover
        (S.window L a) (S.window L (advance S.len_pos a d))⟩
    IsRotation D S ∧
      D.window L ⟨0,S.len_pos⟩=S.window L a ∧
      D.window L d=S.window L (advance S.len_pos a d) := by
  dsimp only
  let D : Genome α :=
    ⟨S.len,S.len_pos, placePair L S.len d.val hd hcover
      (S.window L a) (S.window L (advance S.len_pos a d))⟩
  change IsRotation D S ∧ D.window L ⟨0,S.len_pos⟩=S.window L a ∧
      D.window L d=S.window L (advance S.len_pos a d)
  have hs : D.sym = shifted S.len_pos a S.sym := placePair_eq_shifted S L a d hd hcover
  refine ⟨?_,?_,?_⟩
  · refine ⟨rfl,?_⟩
    change PopulationReduction.RotEquiv S.len_pos D.sym S.sym
    apply shifted_eq_implies_rotation S.len_pos ⟨0,S.len_pos⟩ a
    rw [←hs]
    funext i
    unfold shifted
    simp [Nat.mod_eq_of_lt i.isLt]
  · funext i
    unfold Genome.window Genome.cycl
    rw [hs]
    unfold shifted
    congr 1
    apply Fin.ext
    change (((0+i.val)%S.len+a.val)%S.len) = (a.val+i.val)%S.len
    rw [Nat.zero_add,Nat.mod_add_mod,Nat.add_comm]
  · funext i
    unfold Genome.window Genome.cycl
    rw [hs]
    unfold shifted advance
    congr 1
    apply Fin.ext
    change (((d.val+i.val)%S.len+a.val)%S.len) = (((a.val+d.val)%S.len+i.val)%S.len)
    rw [Nat.mod_add_mod,Nat.mod_add_mod]
    congr 1
    omega

/-- Covering offsets, expressed in terms of the two actual start positions. -/
def coversNear {G : ℕ} (hG : 0<G) (L : ℕ) (a b : Fin G) : Prop :=
  ∃ d : Fin G, G-L≤d.val ∧ d.val≤L ∧ b=advance hG a d

/-- For every fixed first start, at least 2L-G+1 distinct second starts
are covering. This count does not assume independent read strings
(the independent objects are the sampled starts). -/
theorem covering_start_count (G L : ℕ) (hL : L<G) (hGL : G≤2*L)
    (a : Fin G) :
    2*L-G+1 ≤ ((Finset.univ : Finset (Fin G)).filter
      (fun b => coversNear (by omega : 0<G) L a b)).card := by
  classical
  let C := (Finset.univ : Finset (Fin G)).filter
      (fun b => coversNear (by omega : 0<G) L a b)
  let f : Fin (2*L-G+1) → {b : Fin G // b ∈ C} := fun j =>
    let d : Fin G := ⟨G-L+j.val,by omega⟩
    ⟨advance (by omega) a d, by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,d,by dsimp [d];omega,by dsimp [d];omega,rfl⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    have hh := congrArg Subtype.val h
    have hh := advance_injective (by omega : 0<G) a hh
    have hv := congrArg Fin.val hh
    apply Fin.ext
    change G-L+x.val=G-L+y.val at hv
    omega
  have h := Fintype.card_le_of_injective f hf
  have hh : 2*L-G+1 ≤ C.card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using h
  exact hh

/-- In the near regime every first start has a covering-second-start
fraction at least 1/3, as used by the independent-pair repetition. -/
theorem covering_start_fraction (G L : ℕ) (hL : L<G) (hnear : 2*G≤3*L)
    (a : Fin G) :
    (1:ℝ)/3 ≤ (((Finset.univ : Finset (Fin G)).filter
      (fun b => coversNear (by omega : 0<G) L a b)).card : ℝ)/(G:ℝ) := by
  have hc := covering_start_count G L hL (by omega) a
  have hcard : G≤3*((Finset.univ : Finset (Fin G)).filter
      (fun b => coversNear (by omega : 0<G) L a b)).card := by omega
  have hG : 0<(G:ℝ) := by exact_mod_cast (show 0<G by omega)
  apply (le_div_iff₀ hG).mpr
  have hcR : (G:ℝ)≤3*(((Finset.univ : Finset (Fin G)).filter
      (fun b => coversNear (by omega : 0<G) L a b)).card:ℝ) := by exact_mod_cast hcard
  linarith

#print axioms advance_injective
#print axioms placePair_eq_shifted
#print axioms genuine_pair_candidate
#print axioms covering_start_count
#print axioms covering_start_fraction
end AssemblyP1.CleanNearPair
