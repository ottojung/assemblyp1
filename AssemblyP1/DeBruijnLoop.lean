import AssemblyP1.DeBruijnExistence
import AssemblyP1.P2

/-! Adding a single loop to the full-overlap support of a de Bruijn
word. The Eulerian spelling adapter avoids choosing an insertion index. -/
namespace AssemblyP1.DeBruijnLoop

open OrientedRigidity PopulationReduction Finset
open scoped BigOperators
variable {α : Type} [DecidableEq α] [Fintype α]

omit [Fintype α] in
theorem spec_zero_off_support {G L : ℕ} (hG : 0 < G) (S : Fin G → α)
    (w : Fin L → α) (hw : w ∉ support hG S) : specCount hG S w = 0 := by
  by_contra! hn
  exact hw ((mem_support_iff hG S w).mpr (Nat.pos_of_ne_zero hn))

theorem full_out_count {G L : ℕ} (hG : 0 < G) (S : Fin G → α)
    (v : Fin (L-1) → α) :
    ∑ w ∈ eOut winPrefix v, specCount hG S w = nodeCount hG S v := by
  rw [← throughput_eq_nodeCount (L:=L) hG S v]
  symm
  apply Finset.sum_subset
  · intro e he
    have h := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩
  · intro e he hn
    apply spec_zero_off_support hG S
    intro hs
    exact hn (Finset.mem_filter.mpr ⟨hs,(Finset.mem_filter.mp he).2⟩)

theorem full_balance {G L : ℕ} (hG : 0 < G) (S : Fin G → α) :
    CircBalanced winPrefix winSuffix (specCount (L:=L) hG S) := by
  intro v
  by_cases hv : v ∈ genomeNodes (L:=L) hG S
  · have ho : (∑ w ∈ (support (L:=L) hG S).filter (fun e => winPrefix e=v), specCount hG S w) =
        ∑ w ∈ eOut winPrefix v, specCount hG S w := by
      apply Finset.sum_subset
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
      · intro e he hn
        apply spec_zero_off_support hG S
        intro hs
        exact hn (Finset.mem_filter.mpr ⟨hs,(Finset.mem_filter.mp he).2⟩)
    have hi : (∑ w ∈ (support (L:=L) hG S).filter (fun e => winSuffix e=v), specCount hG S w) =
        ∑ w ∈ eIn winSuffix v, specCount hG S w := by
      apply Finset.sum_subset
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
      · intro e he hn
        apply spec_zero_off_support hG S
        intro hs
        exact hn (Finset.mem_filter.mpr ⟨hs,(Finset.mem_filter.mp he).2⟩)
    exact ho.symm.trans ((truth_balanced hG S v hv).trans hi)
  · have ho : ∑ w ∈ eOut winPrefix v, specCount (L:=L) hG S w = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      apply spec_zero_off_support hG S
      intro hs
      exact hv ((Finset.mem_filter.mp hw).2 ▸ (mem_nodes_of_mem_support hG S w hs).1)
    have hi : ∑ w ∈ eIn winSuffix v, specCount (L:=L) hG S w = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      apply spec_zero_off_support hG S
      intro hs
      exact hv ((Finset.mem_filter.mp hw).2 ▸ (mem_nodes_of_mem_support hG S w hs).2)
    exact ho.trans hi.symm

theorem full_total {G L : ℕ} (hG : 0 < G) (S : Fin G → α) :
    ∑ w : Fin L → α, specCount hG S w = G := by
  calc
    _ = ∑ w ∈ support (L:=L) hG S, specCount hG S w := (Finset.sum_subset (Finset.subset_univ _) (fun w _ hw => spec_zero_off_support hG S w hw)).symm
    _ = G := truth_total hG S

omit [Fintype α] in
theorem node_eq_short_spec {G k : ℕ} (hG : 0 < G) (S : Fin G → α)
    (v : Fin k → α) :
    nodeCount (L:=k+1) hG S v = specCount (L:=k) hG S v := rfl

omit [Fintype α] [DecidableEq α] in
theorem window_prefix {G k : ℕ} (hG : 0 < G) (S : Fin G → α) (t : Fin G) :
    winPrefix (window (L:=k+1) hG S t) = window (L:=k) hG S t := rfl

omit [Fintype α] [DecidableEq α] in
theorem window_suffix {G k : ℕ} (hG : 0 < G) (S : Fin G → α) (t : Fin G) :
    winSuffix (window (L:=k+1) hG S t) =
      window (L:=k) hG S ⟨(t.val+1)%G,Nat.mod_lt _ hG⟩ := by
  funext i
  unfold winSuffix window cyc
  apply congrArg S
  apply Fin.ext
  change (t.val+(i.val+1))%G = ((t.val+1)%G+i.val)%G
  rw [Nat.mod_add_mod]
  congr 1
  omega

omit [Fintype α] in
theorem short_count_le_two_fiber {G k : ℕ} (hG : 0 < G) (S : Fin G → α)
    (v : Fin k → α) (a b c : Fin G)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : window hG S a = v) (hb : window hG S b = v) (hc : window hG S c = v) :
    3 ≤ specCount hG S v := by
  have hsub : ({a,b,c}:Finset (Fin G)) ⊆ Finset.univ.filter
      (fun t => window hG S t = v) := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> simp [ha,hb,hc]
  have hh := Finset.card_le_card hsub
  simpa [hab,hac,hbc,specCount] using hh

omit [Fintype α] in
theorem short_count_ge_two {G k : ℕ} (hG : 0 < G) (S : Fin G → α)
    (v : Fin k → α) (a b : Fin G)
    (hab : a ≠ b) (ha : window hG S a = v) (hb : window hG S b = v) :
    2 ≤ specCount hG S v := by
  have hsub : ({a,b}:Finset (Fin G)) ⊆ Finset.univ.filter
      (fun t => window hG S t = v) := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp [ha,hb]
  have hh := Finset.card_le_card hsub
  simpa [hab,specCount] using hh

omit [Fintype α] in
theorem short_count_ge_four {G k : ℕ} (hG : 0 < G) (S : Fin G → α)
    (v : Fin k → α) (a b c d : Fin G)
    (h : SourceFaithfulIs.FourDistinct (S:=mkGenome hG S) a b c d)
    (ha : window hG S a = v) (hb : window hG S b = v)
    (hc : window hG S c = v) (hd : window hG S d = v) :
    4 ≤ specCount hG S v := by
  rcases h with ⟨hab,hac,had,hbc,hbd,hcd⟩
  have hsub : ({a,b,c,d}:Finset (Fin G)) ⊆ Finset.univ.filter
      (fun t => window hG S t = v) := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> simp [ha,hb,hc,hd]
  have hh := Finset.card_le_card hsub
  have hcard : ({a,b,c,d}:Finset (Fin G)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨hab,hac,had⟩),Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨hbc,hbd⟩),Finset.card_insert_of_notMem (by intro hh; exact hcd (Finset.mem_singleton.mp hh)),Finset.card_singleton]
  rw [hcard] at hh
  exact hh

omit [Fintype α] in
/-- A genome whose k-spectrum has at most one label with multiplicity
two, and no larger multiplicities, meets P2 at read length k+1. -/
theorem P2_of_one_double {G k : ℕ} (hG : 0 < G) (S : Fin G → α)
    (v : Fin k → α)
    (hcap : ∀ w : Fin k → α, specCount hG S w ≤ 2)
    (huniq : ∀ w : Fin k → α, 2 ≤ specCount hG S w → w=v) :
    P2 hG (k+1) S := by
  constructor
  · intro e a b c h
    by_contra! hn
    have hk : k ≤ e.val := by omega
    have hab : window (L:=k) hG S a = window hG S b := by
      funext i
      exact h.2.2.2.2.2.1 ⟨i.val,by omega⟩
    have hac : window (L:=k) hG S a = window hG S c := by
      funext i
      exact h.2.2.2.2.2.2.1 ⟨i.val,by omega⟩
    have hh := short_count_le_two_fiber hG S (window (L:=k) hG S a) a b c
      h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 rfl hab.symm hac.symm
    have := hcap (window (L:=k) hG S a)
    omega
  · intro e f a b c d he hf hi
    by_contra! hn
    have hk : k ≤ e.val := by omega
    have hk' : k ≤ f.val := by omega
    have hab : window (L:=k) hG S a = window hG S b := by
      funext i
      exact he.2.2.2.1 ⟨i.val,by omega⟩
    have hcd : window (L:=k) hG S c = window hG S d := by
      funext i
      exact hf.2.2.2.1 ⟨i.val,by omega⟩
    have ha := huniq _ (short_count_ge_two hG S _ a b he.2.2.1 rfl hab.symm)
    have hc := huniq _ (short_count_ge_two hG S _ c d hf.2.2.1 rfl hcd.symm)
    have hh := short_count_ge_four hG S v a b c d hi.1 ha (hab.symm.trans ha) hc (hcd.symm.trans hc)
    have := hcap v
    omega

omit [Fintype α] in
theorem primitive_of_one_count {G L : ℕ} (hG : 0 < G) (S : Fin G → α)
    (w : Fin L → α) (hcount : specCount hG S w = 1) : PopulationReduction.IsPrimitive S := by
  intro hn
  obtain ⟨H,hH,U,q,hq,hGq,hrep⟩ := hn
  have hS : S = repWord hH U q G := funext hrep
  rw [hS,power_spec_rep hH U q hG hGq L] at hcount
  change q * specCount hH U w = 1 at hcount
  have hpos : 0 < specCount hH U w := by
    by_contra! hh
    have hz : specCount hH U w = 0 := by omega
    rw [hz,mul_zero] at hcount
    omega
  have hh := Nat.mul_le_mul_left q (show 1 ≤ specCount hH U w by omega)
  omega

#print axioms P2_of_one_double
#print axioms primitive_of_one_count

end AssemblyP1.DeBruijnLoop
