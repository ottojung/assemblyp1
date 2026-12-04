import AssemblyP1.DeBruijnLoop
import AssemblyP1.FiniteReadRecoveryGenome

/-! The matching linear separation example: a de Bruijn cycle and the
same circulation with one extra loop. -/
namespace AssemblyP1.DeBruijnSharpness

open OrientedRigidity PopulationReduction DeBruijnExistence DeBruijnLoop
open Finset FiniteReadRecovery FiniteReadRecoveryGenome SourceFaithfulIs
open scoped BigOperators
variable {α : Type} [DecidableEq α] [Fintype α]

omit [Fintype α] in
theorem longer_count_cap {G k : ℕ} (hG : 0 < G) (S : Fin G → α)
    (hs : ∀ v : Fin k → α, specCount hG S v = 1)
    (w : Fin (k+1) → α) : specCount hG S w ≤ 1 := by
  have hle : specCount hG S w ≤ specCount hG S (winPrefix w) := by
    unfold specCount
    apply Finset.card_le_card
    intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [← window_prefix hG S t,(Finset.mem_filter.mp ht).2]
  exact hle.trans (le_of_eq (hs (winPrefix w)))

omit [Fintype α] in
theorem loop_absent {G k : ℕ} (hG : 0 < G) (hG2 : 2 ≤ G) (S : Fin G → α)
    (hs : ∀ v : Fin k → α, specCount hG S v = 1)
    (a : α) : specCount hG S (fun _ : Fin (k+1) => a) = 0 := by
  by_contra! hn
  have hm := (mem_support_iff hG S (fun _ : Fin (k+1) => a)).mpr (Nat.pos_of_ne_zero hn)
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hm
  let u : Fin G := ⟨(t.val+1)%G,Nat.mod_lt _ hG⟩
  have htu : t ≠ u := by
    intro he
    have hh := congrArg Fin.val he
    change t.val=(t.val+1)%G at hh
    by_cases h : t.val+1<G
    · rw [Nat.mod_eq_of_lt h] at hh
      omega
    · have h' : t.val+1=G := by omega
      rw [h',Nat.mod_self] at hh
      omega
  have hp : window (L:=k) hG S t = fun _ => a := by
    rw [← window_prefix hG S t,ht]; rfl
  have hq : window (L:=k) hG S u = fun _ => a := by
    rw [← window_suffix hG S t,ht]; rfl
  have hh := short_count_ge_two hG S (fun _ : Fin k => a) t u htu hp hq
  rw [hs] at hh
  omega

/-- A self-loop at a vertex already in the support can be added by
realizing the augmented integer circulation. -/
theorem add_loop {G k : ℕ} (hG : 0 < G) (hk : 0 < k) (S : Fin G → α)
    (a : α) (hnode : specCount hG S (fun _ : Fin k => a) = 1) :
    ∃ (H : ℕ) (hH : 0 < H) (D : Fin H → α),
      H=G+1 ∧ ∀ w : Fin (k+1) → α,
        specCount hH D w = specCount hG S w + (if w=(fun _ => a) then 1 else 0) := by
  classical
  let loop : Fin (k+1) → α := fun _ => a
  let z : (Fin (k+1) → α) → ℕ := fun w => if w=loop then 1 else 0
  let q : (Fin (k+1) → α) → ℕ := fun w => specCount hG S w + z w
  have hloop : winPrefix loop = winSuffix loop := rfl
  have hsumout (v : Fin k → α) : ∑ w ∈ eOut winPrefix v, z w =
      if winPrefix loop=v then 1 else 0 := by
    unfold z eOut
    rw [Finset.sum_ite_eq']
    simp
  have hsumin (v : Fin k → α) : ∑ w ∈ eIn winSuffix v, z w =
      if winSuffix loop=v then 1 else 0 := by
    unfold z eIn
    rw [Finset.sum_ite_eq']
    simp
  have hbal : CircBalanced winPrefix winSuffix q := by
    intro v
    change (∑ w ∈ eOut winPrefix v, (specCount hG S w + z w)) =
      ∑ w ∈ eIn winSuffix v, (specCount hG S w + z w)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
      full_balance hG S v,hsumout,hsumin,hloop]
  let W := insert loop (support (L:=k+1) hG S)
  have hW : ∀ w, w ∈ W ↔ 0 < q w := by
    intro w
    by_cases hw : w=loop
    · subst w
      simp [W,q,z]
    · simp only [W,Finset.mem_insert,hw,false_or,q,z,ite_false,add_zero]
      exact mem_support_iff hG S w
  have hloopnode : winPrefix loop ∈ genomeNodes (L:=k+1) hG S := by
    have hm := (mem_support_iff hG S (fun _ : Fin k => a)).mpr (by omega)
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht⟩
  have hincident (v : Fin k → α) (hv : ∃ e ∈ W, winPrefix e=v ∨ winSuffix e=v) :
      v ∈ genomeNodes (L:=k+1) hG S := by
    obtain ⟨e,he,hv⟩ := hv
    rcases Finset.mem_insert.mp he with rfl|he
    · rcases hv with h|h
      · exact h ▸ hloopnode
      · exact h ▸ (hloop ▸ hloopnode)
    · have hn := mem_nodes_of_mem_support hG S e he
      rcases hv with h|h
      · exact h ▸ hn.1
      · exact h ▸ hn.2
  have hconn : WeakConn winPrefix winSuffix W := by
    intro u v hu hv
    exact reachable_to_upath winPrefix winSuffix (Finset.subset_insert _ _)
      (truth_strongly_connected hG S u (hincident u hu) v (hincident v hv))
  have htot : ∑ w, q w = G+1 := by
    unfold q
    rw [Finset.sum_add_distrib,full_total]
    have hz : ∑ w, z w = 1 := by
      unfold z
      simp
    rw [hz]
  obtain ⟨H,hH,D,hD,hlen⟩ := ScalarPrimitive.spell_exists_circulation
    (G:=G+1) (by omega) (fun _ => a) (by omega : 1 < k+1) q hbal W hW
    ⟨loop,Finset.mem_insert_self _ _⟩ hconn htot
  exact ⟨H,hH,D,hlen,fun w => congrFun hD w⟩

/-- Both constructed words have unique longer read types and at most
one duplicated shorter type. -/
theorem loop_short_spectrum {G H k : ℕ} (hG : 0 < G) (hH : 0 < H)
    (S : Fin G → α) (D : Fin H → α) (a : α)
    (hS : ∀ v : Fin k → α, specCount hG S v = 1)
    (hD : ∀ w : Fin (k+1) → α,
      specCount hH D w = specCount hG S w + (if w=(fun _ => a) then 1 else 0)) :
    ∀ v : Fin k → α, specCount hH D v = 1 + (if v=(fun _ => a) then 1 else 0) := by
  classical
  intro v
  rw [← node_eq_short_spec hH D v,← full_out_count (L:=k+1) hH D v]
  simp only [hD,Finset.sum_add_distrib]
  rw [full_out_count (L:=k+1) hG S v,node_eq_short_spec,hS]
  congr 1
  rw [Finset.sum_ite_eq']
  simp [eOut]
  change (if (fun _ : Fin k => a) = v then 1 else 0) = if v = (fun _ => a) then 1 else 0
  by_cases h : v = (fun _ => a)
  · simp [h]
  · simp [h,Ne.symm h]

/-- Uniform on a support, with a single additional type in the
competitor. -/
theorem affinity_one_added {G H k : ℕ} (hG : 0 < G) (hH : 0 < H)
    (S : Fin G → α) (D : Fin H → α) (a : α)
    (hS : ∀ w : Fin (k+1) → α, specCount hG S w ≤ 1)
    (hloop : specCount hG S (fun _ : Fin (k+1) => a) = 0)
    (hD : ∀ w : Fin (k+1) → α,
      specCount hH D w = specCount hG S w + (if w=(fun _ => a) then 1 else 0)) :
    hellinger (circularReadPMF (mkGenome hG S) (k+1))
      (circularReadPMF (mkGenome hH D) (k+1)) = Real.sqrt ((G:ℝ)/H) := by
  classical
  let p := circularReadPMF (mkGenome hG S) (k+1)
  let q := circularReadPMF (mkGenome hH D) (k+1)
  let A := support (L:=k+1) hG S
  have hp (w : Fin (k+1) → α) : p w = (specCount hG S w:ℝ)/G :=
    circularReadPMF_eq_count _ _ _
  have hq (w : Fin (k+1) → α) : q w = (specCount hH D w:ℝ)/H :=
    circularReadPMF_eq_count _ _ _
  have hc (w : Fin (k+1) → α) (hw : w ∈ A) : specCount hG S w = 1 := by
    have hh := (mem_support_iff hG S w).mp hw
    have := hS w
    omega
  have hd (w : Fin (k+1) → α) (hw : w ∈ A) : specCount hH D w = 1 := by
    have hne : w ≠ (fun _ => a) := by
      intro he
      subst w
      have := hc _ hw
      omega
    rw [hD,hc w hw]
    simp [hne]
  have hcard : A.card = G := by
    have htot := truth_total (L:=k+1) hG S
    change (∑ w ∈ A, specCount hG S w) = G at htot
    have hh : (∑ w ∈ A, specCount hG S w) = ∑ _w ∈ A, 1 :=
      Finset.sum_congr rfl hc
    rw [hh] at htot
    simpa using htot
  change hellinger p q = _
  unfold hellinger
  have hrestrict : (∑ w ∈ A, Real.sqrt (p w*q w)) =
      ∑ w, Real.sqrt (p w*q w) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    rw [hp,spec_zero_off_support hG S w hw]
    simp
  rw [← hrestrict]
  have heq : (∑ w ∈ A, Real.sqrt (p w*q w)) =
      ∑ _w ∈ A, Real.sqrt ((1/(G:ℝ))*(1/(H:ℝ))) := by
    apply Finset.sum_congr rfl
    intro w hw
    rw [hp,hq,hc w hw,hd w hw]
    norm_num
  rw [heq,Finset.sum_const,hcard,nsmul_eq_mul]
  have hGr : 0 < (G:ℝ) := by exact_mod_cast hG
  have hHr : 0 < (H:ℝ) := by exact_mod_cast hH
  have hGroot : 0 < Real.sqrt (G:ℝ) := Real.sqrt_pos_of_pos hGr
  have hHroot : 0 < Real.sqrt (H:ℝ) := Real.sqrt_pos_of_pos hHr
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num : 0 ≤ (1:ℝ)),
    Real.sqrt_div (by norm_num : 0 ≤ (1:ℝ)),Real.sqrt_one,
    Real.sqrt_div hGr.le]
  field_simp
  nlinarith [Real.sq_sqrt hGr.le]

/-- Rationalization gives the manuscript's upper bound. -/
theorem sqrt_ratio_gap_le (G : ℝ) (hG : 0 < G) :
    1 - Real.sqrt (G/(G+1)) ≤ 1/(2*G) := by
  let a := Real.sqrt G
  let b := Real.sqrt (G+1)
  have ha : 0 < a := Real.sqrt_pos_of_pos hG
  have hb : 0 < b := Real.sqrt_pos_of_pos (by linarith)
  have ha2 : a^2=G := Real.sq_sqrt hG.le
  have hb2 : b^2=G+1 := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  rw [Real.sqrt_div hG.le]
  change 1-a/b ≤ 1/(2*G)
  have hid : 1-a/b = 1/(b*(b+a)) := by
    field_simp
    nlinarith
  rw [hid]
  have hden : 2*G ≤ b*(b+a) := by
    have hh := mul_le_mul_of_nonneg_right hab ha.le
    nlinarith
  exact one_div_le_one_div_of_le (by positivity) hden

/-- The complete matching family for every alphabet size and read
length in the paper. -/
theorem exists_sharp_family (k : ℕ) (hk : 0 < k) (hq : 2 ≤ Fintype.card α) :
    ∃ S D : Genome α, S.len=Fintype.card α ^ k ∧ D.len=S.len+1 ∧
      PopulationReduction.IsPrimitive S.sym ∧ PopulationReduction.IsPrimitive D.sym ∧
      P2 S.len_pos (k+1) S.sym ∧ P2 D.len_pos (k+1) D.sym ∧
      circularReadPMF S (k+1) ≠ circularReadPMF D (k+1) ∧
      hellinger (circularReadPMF S (k+1)) (circularReadPMF D (k+1)) =
        Real.sqrt ((S.len:ℝ)/D.len) ∧
      1-hellinger (circularReadPMF S (k+1)) (circularReadPMF D (k+1)) ≤
        1/(2*(S.len:ℝ)) := by
  classical
  have hα : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let a : α := Classical.choice hα
  obtain ⟨G,hG,S,hGeq,hS⟩ := exists_debruijn (α:=α) k hk hq
  have hG2 : 2 ≤ G := by
    rw [hGeq]
    calc 2 ≤ Fintype.card α := hq
         _ ≤ Fintype.card α ^ k := Nat.le_self_pow (by omega) _
  have hloop := loop_absent hG hG2 S hS a
  obtain ⟨H,hH,D,hHeq,hD⟩ := add_loop hG hk S a (hS (fun _ => a))
  have hDs := loop_short_spectrum hG hH S D a hS hD
  have hSp : PopulationReduction.IsPrimitive S :=
    primitive_of_one_count hG S (fun _ : Fin k => a) (hS _)
  have hDp : PopulationReduction.IsPrimitive D := by
    apply primitive_of_one_count hH D (fun _ : Fin (k+1) => a)
    rw [hD,hloop]
    simp
  have hSP2 : P2 hG (k+1) S := P2_of_one_double hG S (fun _ => a)
    (fun w => by rw [hS]; omega) (fun w hw => by rw [hS] at hw; omega)
  have hDP2 : P2 hH (k+1) D := P2_of_one_double hH D (fun _ => a)
    (fun w => by rw [hDs]; split_ifs <;> omega)
    (fun w hw => by rw [hDs] at hw; split_ifs at hw with he; exact he; omega)
  have hne : circularReadPMF (mkGenome hG S) (k+1) ≠
      circularReadPMF (mkGenome hH D) (k+1) := by
    intro he
    have hh := congrFun he (fun _ => a)
    rw [circularReadPMF_eq_count,circularReadPMF_eq_count] at hh
    change (specCount hG S (fun _ : Fin (k+1) => a):ℝ)/G =
      (specCount hH D (fun _ : Fin (k+1) => a):ℝ)/H at hh
    rw [hD,hloop] at hh
    simp at hh
    exact (Nat.ne_of_gt hH) (by exact_mod_cast hh.symm)
  have ha := affinity_one_added hG hH S D a (longer_count_cap hG S hS) hloop hD
  refine ⟨mkGenome hG S,mkGenome hH D,hGeq,hHeq,hSp,hDp,hSP2,hDP2,hne,ha,?_⟩
  change 1-hellinger (circularReadPMF (mkGenome hG S) (k+1))
    (circularReadPMF (mkGenome hH D) (k+1)) ≤ 1/(2*(G:ℝ))
  rw [ha,hHeq]
  push_cast
  exact sqrt_ratio_gap_le G (by exact_mod_cast hG)

#print axioms exists_sharp_family
#print axioms add_loop
#print axioms loop_short_spectrum

end AssemblyP1.DeBruijnSharpness
