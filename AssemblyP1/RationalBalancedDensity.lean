import AssemblyP1.UnrestrictedRationalFlowMax
import AssemblyP1.RationalDifferenceConstraints

/-! Real balanced read laws can be approximated by strictly positive
rational balanced laws. A finite family of integer walks to a root
provides an exact rational correction of divergence. This avoids
assuming a real cycle-decomposition theorem. -/
namespace AssemblyP1.RationalBalancedDensity
open SourceFaithfulIs ExactReadLikelihood OrientedRigidity PopulationReduction
open RationalDifferenceConstraints UnrestrictedRationalFlowMax
open scoped BigOperators Topology
open Filter Set

section Correction

variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

def divergence {K : Type} [CommRing K] (tail head : E → V) (q : E → K) (v : V) : K :=
  ∑ e, q e * ((if tail e=v then 1 else 0) - (if head e=v then 1 else 0))

omit [Fintype V] [DecidableEq E] in
theorem divergence_eq {K : Type} [CommRing K] (tail head : E → V)
    (q : E → K) (v : V) :
    divergence tail head q v =
      (∑ e, if tail e=v then q e else 0) - ∑ e, if head e=v then q e else 0 := by
  simp [divergence,mul_sub,Finset.sum_sub_distrib,mul_ite]

omit [DecidableEq E] in
theorem divergence_sum {K : Type} [CommRing K] (tail head : E → V) (q : E → K) :
    (∑ v, divergence tail head q v)=0 := by
  classical
  unfold divergence
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  simp

omit [Fintype V] in
/-- Select a path from each vertex to a fixed root, and retain only
its integer edge multiplicities. -/
theorem exists_paths (tail head : E → V) (root : V)
    (hc : ∀ u v, Reachable tail head Finset.univ u v) :
    ∃ c : V → E → ℕ, ∀ v x,
      divergence tail head (fun e => (c v e:ℤ)) x =
        (if v=x then 1 else 0) - (if root=x then 1 else 0) := by
  have h (v : V) : ∃ c : E → ℕ, ∀ x,
      divergence tail head (fun e => (c e:ℤ)) x =
        (if v=x then 1 else 0) - (if root=x then 1 else 0) := by
    obtain ⟨k,hk⟩ := walk_of_reachable tail head (fun _ => 0) (hc v root)
    obtain ⟨c,_,hd⟩ := walk_counts tail head (fun _ => 0) hk
    exact ⟨c,hd⟩
  choose c h using h
  exact ⟨c,h⟩

omit [Fintype V] [DecidableEq E] in
theorem path_divergence_cast {K : Type} [CommRing K] (tail head : E → V)
    (root : V) (c : V → E → ℕ)
    (hc : ∀ v x, divergence tail head (fun e => (c v e:ℤ)) x =
        (if v=x then 1 else 0) - (if root=x then 1 else 0))
    (v x : V) :
    divergence tail head (fun e => (c v e:K)) x =
        (if v=x then 1 else 0) - (if root=x then 1 else 0) := by
  have h := congrArg (fun z : ℤ => (z:K)) (hc v x)
  unfold divergence at h ⊢
  push_cast at h
  exact h

/-- Subtract the measured divergence times a path vector to the root.
The result is exactly balanced over either the reals or the rationals. -/
def correct {K : Type} [CommRing K] (tail head : E → V)
    (c : V → E → ℕ) (q : E → K) (e : E) : K :=
  q e - ∑ v, divergence tail head q v * (c v e:K)

omit [DecidableEq E] in
theorem correct_balanced {K : Type} [CommRing K] (tail head : E → V)
    (root : V) (c : V → E → ℕ)
    (hc : ∀ v x, divergence tail head (fun e => (c v e:ℤ)) x =
        (if v=x then 1 else 0) - (if root=x then 1 else 0))
    (q : E → K) (x : V) :
    divergence tail head (correct tail head c q) x=0 := by
  classical
  have hsplit :
      divergence tail head (correct tail head c q) x =
        divergence tail head q x -
          ∑ v, divergence tail head q v *
            divergence tail head (fun e => (c v e:K)) x := by
    unfold divergence correct
    simp only [sub_mul,Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    conv_rhs => rw [← Finset.sum_mul]
    change (∑ e, divergence tail head q v * (c v e:K) * ((if tail e=x then 1 else 0)-(if head e=x then 1 else 0))) = divergence tail head q v * (∑ e,(c v e:K)*((if tail e=x then 1 else 0)-(if head e=x then 1 else 0)))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hsplit]
  simp_rw [path_divergence_cast tail head root c hc,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  split_ifs with hr
  · rw [divergence_sum]
    ring
  · simp

omit [DecidableEq E] in
theorem correct_fixed {K : Type} [CommRing K] (tail head : E → V)
    (c : V → E → ℕ) (q : E → K)
    (hq : ∀ v, divergence tail head q v=0) :
    correct tail head c q=q := by
  funext e
  simp [correct,hq]

omit [DecidableEq E] in
theorem correct_continuous (tail head : E → V) (c : V → E → ℕ) :
    Continuous (fun q : E → ℝ => correct tail head c q) := by
  unfold correct divergence
  fun_prop

omit [DecidableEq E] in
theorem correct_cast (tail head : E → V) (c : V → E → ℕ) (q : E → ℚ) :
    (fun e => ((correct (K:=ℚ) tail head c q e : ℚ):ℝ)) =
      correct tail head c (fun e => (q e:ℝ)) := by
  funext e
  unfold correct divergence
  push_cast
  simp only [apply_ite,Rat.cast_one,Rat.cast_zero]

end Correction

section GenomeLaws
variable {α : Type} [DecidableEq α] [Fintype α]

def RealBalancedLaw (L : ℕ) (q : (Fin L → α) → ℝ) : Prop :=
  (∀ e, 0 ≤ q e) ∧ (∑ e, q e = 1) ∧
    (∀ v : Fin (L-1) → α,
      (∑ e, if winPrefix e=v then q e else 0) =
        ∑ e, if winSuffix e=v then q e else 0)

theorem realBalanced_cast (L : ℕ) (q : (Fin L → α) → ℚ)
    (hq : BalancedLaw L q) : RealBalancedLaw L (fun e => (q e:ℝ)) := by
  classical
  refine ⟨fun e => by dsimp; exact_mod_cast hq.1 e,?_,?_⟩
  · dsimp
    exact_mod_cast hq.2.1
  · intro v
    have hv := hq.2.2 v
    rw [← Finset.sum_filter,← Finset.sum_filter] at hv ⊢
    exact_mod_cast hv

/-- Rational balanced laws with full support are dense at every strictly
positive real balanced law. -/
theorem positive_law_in_closure (S : Genome α) (L : ℕ) (hL : 1<L)
    (p : (Fin L → α) → ℝ) (hp : RealBalancedLaw L p) (hpos : ∀ e,0<p e) :
    p ∈ closure (Set.range (fun D : Genome α => fun e => (readMass D L e:ℝ))) := by
  classical
  let root : Fin (L-1) → α := fun _ => S.sym ⟨0,S.len_pos⟩
  have hc (u v : Fin (L-1) → α) : Reachable winPrefix winSuffix Finset.univ u v := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    exact DeBruijnExistence.all_edges_reachable m u v
  obtain ⟨c,hc⟩ := exists_paths winPrefix winSuffix root hc
  let C : ((Fin L → α) → ℝ) → (Fin L → α) → ℝ := correct winPrefix winSuffix c
  let M (q : (Fin L → α) → ℝ) := ∑ e,C q e
  let P (q : (Fin L → α) → ℝ) := fun e => C q e / M q
  have hC : Continuous C := correct_continuous _ _ _
  have hM : Continuous M := by unfold M; fun_prop
  have hCp : C p=p := by
    apply correct_fixed
    intro v
    rw [divergence_eq,hp.2.2 v,sub_self]
  have hMp : M p=1 := by simp [M,hCp,hp.2.1]
  have hPp : P p=p := by funext e; simp [P,hMp,hCp]
  have hPc : ContinuousAt P p := by
    apply continuousAt_pi'
    intro e
    exact ((continuous_apply e).comp hC).continuousAt.div hM.continuousAt (by simp [hMp])
  rw [mem_closure_iff]
  intro U hU hpU
  have hU' : U ∈ nhds (P p) := by rw [hPp]; exact hU.mem_nhds hpU
  have hnear : ∀ᶠ q in nhds p, P q ∈ U := hPc hU'
  have hnearpos : ∀ᶠ q in nhds p, ∀ e,0<C q e := by
    rw [Filter.eventually_all]
    intro e
    have hh : Continuous (fun q => C q e) := (continuous_apply e).comp hC
    exact (isOpen_lt continuous_const hh).mem_nhds (by change 0<C p e; rw [hCp]; exact hpos e)
  have hnearM : ∀ᶠ q in nhds p, 0<M q :=
    (isOpen_lt continuous_const hM).mem_nhds (by change 0<M p; rw [hMp]; norm_num)
  have hnearAll := hnear.and (hnearpos.and hnearM)
  have hd : DenseRange (fun r : (Fin L → α) → ℚ => fun e => (r e:ℝ)) :=
    DenseRange.piMap (fun _ => (Rat.denseRange_cast (𝕜 := ℝ)))
  obtain ⟨W,hW,hWo,hpW⟩ := mem_nhds_iff.mp hnearAll
  obtain ⟨r,hr⟩ := hd.exists_mem_open hWo ⟨p,hpW⟩
  obtain ⟨hrU,hrpos,hrM⟩ := hW hr
  let cq : (Fin L → α) → ℚ := correct winPrefix winSuffix c r
  let mq : ℚ := ∑ e,cq e
  let q : (Fin L → α) → ℚ := fun e => cq e / mq
  have hcastC : (fun e => (cq e:ℝ)) = C (fun e => (r e:ℝ)) := correct_cast _ _ _ _
  have hcastM : (mq:ℝ)=M (fun e => (r e:ℝ)) := by
    simp only [mq,Rat.cast_sum,M,← hcastC]
  have hmqR : 0 < (mq:ℝ) := by rw [hcastM]; exact hrM
  have hmq : 0 < mq := by exact_mod_cast hmqR
  have hqpos : ∀ e,0<q e := by
    intro e
    have h := hrpos e
    rw [← hcastC] at h
    change 0 < (cq e:ℝ) at h
    change 0 < cq e / mq
    exact div_pos (by exact_mod_cast h) hmq
  have hq : BalancedLaw L q := by
    refine ⟨fun e => (hqpos e).le,?_,?_⟩
    · dsimp [q]
      rw [← Finset.sum_div]
      exact div_self hmq.ne'
    · intro v
      have h := correct_balanced winPrefix winSuffix root c hc r v
      rw [divergence_eq,sub_eq_zero] at h
      change (∑ e, if winPrefix e=v then cq e else 0) =
        ∑ e, if winSuffix e=v then cq e else 0 at h
      rw [← Finset.sum_filter,← Finset.sum_filter] at h ⊢
      dsimp [q]
      rw [← Finset.sum_div,← Finset.sum_div,h]
  obtain ⟨D,hD⟩ := full_support_realization S L hL q hq hqpos
  refine ⟨fun e => (readMass D L e:ℝ),?_,⟨D,rfl⟩⟩
  have heq : (fun e => (readMass D L e:ℝ)) = P (fun e => (r e:ℝ)) := by
    rw [hD]
    funext e
    simp only [q,Rat.cast_div,P,hcastM,← hcastC]
  rwa [heq]

/-- Mixing two real balanced laws preserves nonnegativity, normalization
and balance. -/
theorem real_mix_balanced (L : ℕ) (p q : (Fin L → α) → ℝ)
    (hp : RealBalancedLaw L p) (hq : RealBalancedLaw L q)
    (r : ℝ) (hr : 0≤r) (hr1 : r≤1) :
    RealBalancedLaw L (fun e => (1-r)*p e+r*q e) := by
  classical
  obtain ⟨hp0,hpm,hpb⟩ := hp
  obtain ⟨hq0,hqm,hqb⟩ := hq
  refine ⟨fun e => add_nonneg (mul_nonneg (sub_nonneg.mpr hr1) (hp0 e)) (mul_nonneg hr (hq0 e)),?_,?_⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hpm,hqm]
    ring
  · intro v
    have hs (f : (Fin L → α) → (Fin (L-1) → α)) :
        (∑ e, if f e=v then (1-r)*p e+r*q e else 0) =
          (1-r)*(∑ e, if f e=v then p e else 0) +
            r*(∑ e, if f e=v then q e else 0) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp
    rw [hs winPrefix,hs winSuffix,hpb v,hqb v]

/-- Every real normalized balanced law, including disconnected boundary
laws, is in the closure of realizable circular-genome read laws. -/
theorem real_balanced_in_closure (S : Genome α) (L : ℕ) (hL : 1<L)
    (p : (Fin L → α) → ℝ) (hp : RealBalancedLaw L p) :
    p ∈ closure (Set.range (fun D : Genome α => fun e => (readMass D L e:ℝ))) := by
  classical
  obtain ⟨u,hu,hup⟩ := exists_positive_balanced S L hL
  let q : (Fin L → α) → ℝ := fun e => (u e:ℝ)
  have hq : RealBalancedLaw L q := realBalanced_cast L u hu
  have hqp : ∀ e,0<q e := fun e => by dsimp [q]; exact_mod_cast hup e
  let F (r : ℝ) := fun e => (1-r)*p e+r*q e
  have hF : Continuous F := by unfold F; fun_prop
  have hF0 : F 0=p := by funext e; simp [F]
  let A := closure (Set.range (fun D : Genome α => fun e => (readMass D L e:ℝ)))
  have hclosed : IsClosed A := isClosed_closure
  have hin : ∀ r ∈ Set.Ioc (0:ℝ) 1, F r ∈ A := by
    intro r hr
    have hm := real_mix_balanced L p q hp hq r hr.1.le hr.2
    have hpos : ∀ e,0<F r e := fun e =>
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2) (hp.1 e))
        (mul_pos hr.1 (hqp e))
    exact positive_law_in_closure S L hL (F r) hm hpos
  have hsubset : Set.Ioc (0:ℝ) 1 ⊆ F ⁻¹' A := hin
  have hcl := closure_minimal hsubset (hclosed.preimage hF)
  have hzero : (0:ℝ) ∈ closure (Set.Ioc (0:ℝ) 1) := by
    rw [closure_Ioc (by norm_num : (0:ℝ)≠1)]
    simp
  have hmem : F 0 ∈ A := hcl hzero
  rwa [hF0] at hmem

/-- The closure of actual genome laws is exactly the real balanced
polytope. The reverse inclusion follows from closedness of the finite
balance and normalization equations. -/
theorem real_balanced_closed (L : ℕ) :
    IsClosed {q : (Fin L → α) → ℝ | RealBalancedLaw L q} := by
  classical
  have hnonneg : IsClosed {q : (Fin L → α) → ℝ | ∀ e,0≤q e} := by
    rw [show {q : (Fin L → α) → ℝ | ∀ e,0≤q e} =
      ⋂ e : Fin L → α, {q | 0≤q e} by ext q; simp]
    exact isClosed_iInter (fun e => isClosed_le continuous_const (continuous_apply e))
  have hsum : IsClosed {q : (Fin L → α) → ℝ | ∑ e,q e=1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hbal : IsClosed {q : (Fin L → α) → ℝ |
      ∀ v : Fin (L-1) → α, divergence winPrefix winSuffix q v=0} := by
    rw [show {q : (Fin L → α) → ℝ | ∀ v : Fin (L-1) → α, divergence winPrefix winSuffix q v=0} =
      ⋂ v : Fin (L-1) → α,{q | divergence winPrefix winSuffix q v=0} by ext q; simp]
    apply isClosed_iInter
    intro v
    apply isClosed_eq _ continuous_const
    unfold divergence
    fun_prop
  rw [show {q : (Fin L → α) → ℝ | RealBalancedLaw L q} =
      {q | ∀ e,0≤q e} ∩ ({q | ∑ e,q e=1} ∩
        {q | ∀ v : Fin (L-1) → α, divergence winPrefix winSuffix q v=0}) by
    ext q
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,RealBalancedLaw,divergence_eq,sub_eq_zero]]
  exact hnonneg.inter (hsum.inter hbal)

theorem real_balanced_eq_closure (S : Genome α) (L : ℕ) (hL : 1<L) :
    closure (Set.range (fun D : Genome α => fun e => (readMass D L e:ℝ))) =
      {q | RealBalancedLaw L q} := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (real_balanced_closed L)
    rintro _ ⟨D,rfl⟩
    exact realBalanced_cast L (readMass D L) (readMass_balancedLaw D L)
  · intro q hq
    exact real_balanced_in_closure S L hL q hq

#print axioms real_balanced_eq_closure
#print axioms positive_law_in_closure
end GenomeLaws
end AssemblyP1.RationalBalancedDensity
