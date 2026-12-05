import AssemblyP1.UnrestrictedBranchingRate
import AssemblyP1.UnrestrictedPotentialCertificate
import AssemblyP1.MultinomialLocalLower

/-! A full-dimensional box of integer vertex potentials gives distinct
central multinomial count profiles satisfying every unrestricted ML
inequality, including absent edges. -/
namespace AssemblyP1.BranchingPotentialBox
open SourceFaithfulIs ExactReadLikelihood OrientedRigidity PopulationReduction
open UnrestrictedRationalRealization UnrestrictedLikelihoodStationarity
open UnrestrictedPotentialCertificate UnrestrictedBranchingRate
open FiniteReadRecovery FiniteReadRecoveryGenome CountTupleFibre MultinomialLocalLower
open scoped Classical BigOperators
variable {α : Type} [Fintype α] [DecidableEq α]

abbrev edges (S : Genome α) (L : ℕ) := support (L:=L) S.len_pos S.sym
abbrev vertices (S : Genome α) (L : ℕ) := genomeNodes (L:=L) S.len_pos S.sym
abbrev Vertex (L : ℕ) := Fin (L-1) → α

/-- A root chosen from the nonempty support vertex set. -/
def root (S : Genome α) (L : ℕ) : Vertex (α:=α) L :=
  nodeWindow S.len_pos S.sym ⟨0,S.len_pos⟩

omit [Fintype α] in
theorem root_mem (S : Genome α) (L : ℕ) : root S L ∈ vertices S L :=
  Finset.mem_image.mpr ⟨⟨0,S.len_pos⟩,Finset.mem_univ _,rfl⟩

abbrev Box (S : Genome α) (L k : ℕ) :=
  (v : (vertices S L).erase (root S L)) → Fin (k+1)

noncomputable def pot {S : Genome α} {L k : ℕ} (z : Box S L k)
    (v : Vertex (α:=α) L) : ℕ :=
  if hv : v ∈ (vertices S L).erase (root S L) then (z ⟨v,hv⟩).val else 0

omit [Fintype α] in
theorem pot_le {S : Genome α} {L k : ℕ} (z : Box S L k) (v : Vertex (α:=α) L) :
    pot z v ≤ k := by
  unfold pot
  split_ifs with hv
  · have h := (z ⟨v,hv⟩).isLt
    omega
  · omega

omit [Fintype α] in
theorem pot_root {S : Genome α} {L k : ℕ} (z : Box S L k) :
    pot z (root S L)=0 := by simp [pot]

/-- n=G*t. Shift each expected count by its capacity times the
potential difference. The use of naturals is exact when k < t. -/
noncomputable def profile (S : Genome α) (L t k : ℕ) (z : Box S L k)
    (e : Fin L → α) : ℕ :=
  readCount S L e * (t+pot z (winPrefix e)-pot z (winSuffix e))

omit [Fintype α] in
theorem profile_cast (S : Genome α) (L t k : ℕ) (z : Box S L k)
    (ht : k ≤ t) (e : Fin L → α) :
    (profile S L t k z e:ℝ) =
      (readCount S L e:ℝ)*((t:ℝ)+pot z (winPrefix e)-pot z (winSuffix e)) := by
  have hle : pot z (winSuffix e) ≤ t+pot z (winPrefix e) := by
    have h := pot_le z (winSuffix e)
    omega
  unfold profile
  rw [Nat.cast_mul,Nat.cast_sub hle,Nat.cast_add]

omit [Fintype α] in
theorem profile_cast_rat (S : Genome α) (L t k : ℕ) (z : Box S L k)
    (ht : k ≤ t) (e : Fin L → α) :
    (profile S L t k z e:ℚ) =
      (readCount S L e:ℚ)*((t:ℚ)+pot z (winPrefix e)-pot z (winSuffix e)) := by
  have hle : pot z (winSuffix e) ≤ t+pot z (winPrefix e) := by
    have h := pot_le z (winSuffix e)
    omega
  unfold profile
  rw [Nat.cast_mul,Nat.cast_sub hle,Nat.cast_add]

omit [Fintype α] in
theorem readCount_pos_iff (S : Genome α) (L : ℕ) (e : Fin L → α) :
    0 < readCount S L e ↔ e ∈ edges S L :=
  (mem_support_iff S.len_pos S.sym e).symm

omit [Fintype α] in
theorem profile_zero_off (S : Genome α) (L t k : ℕ) (z : Box S L k)
    (e : Fin L → α) (he : e ∉ edges S L) : profile S L t k z e=0 := by
  have hz : readCount S L e=0 := Nat.eq_zero_of_not_pos (fun h => he ((readCount_pos_iff S L e).mp h))
  simp [profile,hz]

omit [Fintype α] in
theorem profile_pos (S : Genome α) (L t k : ℕ) (z : Box S L k)
    (ht : k < t) (e : Fin L → α) (he : e ∈ edges S L) : 0<profile S L t k z e := by
  unfold profile
  apply Nat.mul_pos ((readCount_pos_iff S L e).mpr he)
  have h := pot_le z (winSuffix e)
  omega

theorem profile_total (S : Genome α) (L t k : ℕ) (z : Box S L k) (ht : k≤t) :
    ∑ e,profile S L t k z e=S.len*t := by
  have hb (v : Vertex (α:=α) L) :
      (∑ e, if winPrefix e=v then (readCount S L e:ℝ) else 0) =
        ∑ e, if winSuffix e=v then (readCount S L e:ℝ) else 0 := by
    have h := readCount_balanced S L v
    unfold eOut eIn at h
    rw [← Finset.sum_filter,← Finset.sum_filter]
    exact_mod_cast h
  have hc := balanced_potential_cancellation winPrefix winSuffix
    (fun e => (readCount S L e:ℝ)) (fun v => (pot z v:ℝ)) hb
  have hsum : ∑ e,(readCount S L e:ℝ)=S.len := by
    exact_mod_cast (PopulationReduction.spec_sum_total (L:=L) S.len_pos S.sym)
  have hR : ∑ e,(profile S L t k z e:ℝ)=(S.len:ℝ)*t := by
    simp_rw [profile_cast S L t k z ht,mul_sub,mul_add]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hsum]
    simp_rw [mul_sub,Finset.sum_sub_distrib] at hc
    linarith
  exact_mod_cast hR

theorem profile_total_on (S : Genome α) (L t k : ℕ) (z : Box S L k) (ht : k≤t) :
    ∑ e ∈ edges S L,profile S L t k z e=S.len*t := by
  rw [← profile_total S L t k z ht]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  exact profile_zero_off S L t k z e he

omit [Fintype α] in
/-- Different rooted potentials give different count profiles, since
positive capacities determine potential differences along support paths. -/
theorem profile_injective (S : Genome α) (L t k : ℕ) (ht : k≤t) :
    Function.Injective (profile S L t k) := by
  intro z w h
  have hdiff (e : Fin L → α) (he : e ∈ edges S L) :
      (pot z (winSuffix e):ℝ)-(pot w (winSuffix e):ℝ) =
        (pot z (winPrefix e):ℝ)-(pot w (winPrefix e):ℝ) := by
    have hh := congrArg (fun q : ℕ => (q:ℝ)) (congrFun h e)
    rw [profile_cast S L t k z ht,profile_cast S L t k w ht] at hh
    have hp : 0 < (readCount S L e:ℝ) := by exact_mod_cast (readCount_pos_iff S L e).mpr he
    have heq := mul_left_cancel₀ hp.ne' hh
    linarith
  have hpot (v : Vertex (α:=α) L) (hv : v ∈ vertices S L) : pot z v=pot w v := by
    have hreach := truth_strongly_connected (L:=L) S.len_pos S.sym (root S L) (root_mem S L) v hv
    have hzero : (pot z v:ℝ)-(pot w v:ℝ)=0 := by
      induction hreach with
      | refl => simp [pot_root]
      | step f hreach hf ht hh ih =>
        rw [← hh,hdiff f hf,ht]
        exact ih (ht ▸ (mem_nodes_of_mem_support S.len_pos S.sym f hf).1)
    exact_mod_cast sub_eq_zero.mp hzero
  funext v
  apply Fin.ext
  have he := hpot v.val (Finset.mem_of_mem_erase v.property)
  simpa only [pot,dite_eq_left v.property] using he

/-- Every count profile in the box is within G sqrt(n) of its mean,
for k²≤t and n=G*t. -/
theorem profile_close (S : Genome α) (L t k : ℕ) (z : Box S L k)
    (ht : k≤t) (hk : k*k ≤ t) (e : Fin L → α) :
    |(profile S L t k z e:ℝ)-(S.len*t:ℕ)*circularReadPMF S L e| ≤
      (S.len:ℝ)*Real.sqrt (S.len*t:ℕ) := by
  have hG : 0 < (S.len:ℝ) := by exact_mod_cast S.len_pos
  have hn : t ≤ S.len*t := by
    have h := Nat.mul_le_mul_right t S.len_pos
    simpa using h
  have hkR : (k:ℝ) ≤ Real.sqrt (S.len*t:ℕ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast (show k^2≤S.len*t from by rw [pow_two]; exact hk.trans hn)
  have hc : readCount S L e≤S.len := by
    rw [← PopulationReduction.spec_sum_total (L:=L) S.len_pos S.sym]
    exact Finset.single_le_sum (f:=readCount S L) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  have hmean : (S.len*t:ℕ)*circularReadPMF S L e=(readCount S L e:ℝ)*t := by
    rw [← readMass_eq_circularReadPMF,readMass]
    push_cast
    field_simp [hG.ne']
  rw [hmean,profile_cast S L t k z ht]
  have hdiff : |(pot z (winPrefix e):ℝ)-(pot z (winSuffix e):ℝ)| ≤ k := by
    have h1 : (pot z (winPrefix e):ℝ)≤k := by exact_mod_cast pot_le z (winPrefix e)
    have h2 : (pot z (winSuffix e):ℝ)≤k := by exact_mod_cast pot_le z (winSuffix e)
    apply abs_le.mpr
    constructor <;> linarith [show (0:ℝ)≤pot z (winPrefix e) by positivity,
      show (0:ℝ)≤pot z (winSuffix e) by positivity]
  rw [show (readCount S L e:ℝ)*((t:ℝ)+pot z (winPrefix e)-pot z (winSuffix e)) -
      (readCount S L e:ℝ)*t =
        (readCount S L e:ℝ)*((pot z (winPrefix e):ℝ)-(pot z (winSuffix e):ℝ)) by ring,
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤readCount S L e)]
  apply mul_le_mul (by exact_mod_cast hc) (hdiff.trans hkR) (abs_nonneg _) (by positivity)

/-- A profile-matching sample satisfies the full rational-potential
certificate for unrestricted maximum likelihood. -/
theorem profile_max (S : Genome α) (L t k : ℕ) (hL : 2≤L)
    (z : Box S L k) (ht : k≤t) (r : Fin (S.len*t) → Fin L → α)
    (hr : ∀ e, observedCount r e=profile S L t k z e) :
    ∀ D : Genome α, iidLikelihood D L (S.len*t) r ≤ iidLikelihood S L (S.len*t) r := by
  have hG : 0<(S.len:ℚ) := by exact_mod_cast S.len_pos
  apply (unrestricted_max_iff_potential S L (S.len*t) (by omega) r).mpr
  refine ⟨?_,fun v => (S.len:ℚ)*pot z v,?_⟩
  · intro i
    have he := (observed_pos_iff L (S.len*t) r (r i)).mpr ⟨i,rfl⟩
    rw [hr] at he
    have hc : 0<readCount S L (r i) := by
      by_contra hn
      simp [profile,Nat.eq_zero_of_not_pos hn] at he
    unfold readMass
    exact div_pos (by exact_mod_cast hc) hG
  · intro e
    by_cases he : 0<readMass S L e
    · have hc : 0<(readCount S L e:ℚ) := by
        unfold readMass at he
        exact (div_pos_iff_of_pos_right hG).mp he
      have hh : (S.len:ℚ)*pot z (winSuffix e)-(S.len:ℚ)*pot z (winPrefix e) =
          edgeCost S L (S.len*t) r e := by
        unfold edgeCost readMass
        rw [hr,profile_cast_rat S L t k z ht]
        push_cast
        field_simp [hG.ne',hc.ne']
        ring
      exact ⟨hh.le,fun _ => hh⟩
    · have hz : readMass S L e=0 :=
        le_antisymm (le_of_not_gt he) ((readMass_law S L).1 e)
      have hu : (pot z (winSuffix e):ℚ)≤t := by exact_mod_cast (pot_le z (winSuffix e)).trans ht
      have hl : (0:ℚ)≤pot z (winPrefix e) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hu hG.le
      unfold edgeCost
      rw [hz,div_zero,sub_zero]
      push_cast
      constructor
      · nlinarith
      · exact fun hp => False.elim ((lt_irrefl (0:ℚ)) hp)

omit [Fintype α] in
/-- Count of the entire rooted potential box. -/
theorem box_card (S : Genome α) (L k : ℕ) :
    Fintype.card (Box S L k)=(k+1)^((vertices S L).card-1) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
    Finset.card_erase_of_mem (root_mem S L)]

omit [Fintype α] in
theorem count_eq_observed {L n : ℕ} (r : Fin n → Fin L → α) (e : Fin L → α) :
    count r e=observedCount r e := by
  unfold count observedCount
  rw [Finset.card_filter]

omit [Fintype α] in
theorem pmf_positive_on (S : Genome α) (L : ℕ) (e : Fin L → α)
    (he : e ∈ edges S L) : 0<circularReadPMF S L e := by
  rw [← readMass_eq_circularReadPMF]
  exact_mod_cast ((readMass_support S L).1 e).mp he

theorem pmf_sum_on (S : Genome α) (L : ℕ) :
    ∑ e ∈ edges S L,circularReadPMF S L e=1 := by
  rw [← (circularReadPMF_isPmf S L).2]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  have hz : readCount S L e=0 := Nat.eq_zero_of_not_pos
    (fun h => he ((readCount_pos_iff S L e).mp h))
  rw [← readMass_eq_circularReadPMF,readMass,hz]
  simp

/-- Probability masses of the mutually disjoint central profiles add,
and all their samples are successes. -/
theorem box_mass_le_success (S : Genome α) (L t k : ℕ) (hL : 2≤L) (ht : k≤t) :
    (∑ z : Box S L k, eventProb (circularReadPMF S L) (S.len*t)
      (fun r => ∀ e,count r e=profile S L t k z e)) ≤ successProb S L (S.len*t) := by
  classical
  unfold eventProb successProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r _
  let P : Box S L k → Prop := fun z => ∀ e,count r e=profile S L t k z e
  have hnonneg := tupleLikelihood_nonneg (circularReadPMF S L) (S.len*t) r
    (circularReadPMF_isPmf S L).1
  by_cases hex : ∃ z, P z
  · obtain ⟨z,hz⟩ := hex
    have hmax := profile_max S L t k hL z ht r (fun e => (count_eq_observed r e).symm.trans (hz e))
    have hother (w : Box S L k) (hw : w≠z) : ¬ P w := by
      intro h
      apply hw
      exact profile_injective S L t k ht (funext (fun e => (h e).symm.trans (hz e)))
    rw [ite_eq_left hmax]
    change (∑ w : Box S L k, if P w then tupleLikelihood (circularReadPMF S L) (S.len*t) r else 0) ≤ _
    rw [Finset.sum_eq_single z]
    · rw [ite_eq_left hz]
    · intro w _ hw
      rw [ite_eq_right (hother w hw)]
    · intro hz'
      exact False.elim (hz' (Finset.mem_univ z))
  · have hnone (z : Box S L k) : ¬ P z := fun h => hex ⟨z,h⟩
    change (∑ z : Box S L k, if P z then tupleLikelihood (circularReadPMF S L) (S.len*t) r else 0) ≤ _
    simp only [hnone,ite_false,Finset.sum_const_zero]
    split_ifs
    · exact hnonneg
    · rfl

/-- The finite quantitative bound before evaluating the size of the
square-root box. -/
theorem box_lower_bound (S : Genome α) (L t k : ℕ) (hL : 2≤L)
    (ht : k < t) (hk : k*k ≤ t) :
    (((k+1)^((vertices S L).card-1):ℕ):ℝ) *
      (Real.exp (lowerConstant (edges S L) (circularReadPMF S L) S.len) *
        ((S.len*t:ℕ):ℝ)^((1-((edges S L).card:ℝ))/2)) ≤ successProb S L (S.len*t) := by
  have hN : 0<S.len*t := Nat.mul_pos S.len_pos (by omega)
  let C := Real.exp (lowerConstant (edges S L) (circularReadPMF S L) S.len) *
        ((S.len*t:ℕ):ℝ)^((1-((edges S L).card:ℝ))/2)
  have hmass (z : Box S L k) : C ≤
      eventProb (circularReadPMF S L) (S.len*t) (fun r => ∀ e,count r e=profile S L t k z e) := by
    rw [count_event_probability_on (edges S L) _ _ _ (profile_total_on S L t k z ht.le)
      (profile_zero_off S L t k z)]
    exact typeMass_lower (edges S L) _ _ _ _ hN (by positivity)
      (pmf_positive_on S L) (pmf_sum_on S L) (profile_pos S L t k z ht)
      (profile_total_on S L t k z ht.le) (fun e _ => profile_close S L t k z ht.le hk e)
  have hh := Finset.sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset (Box S L k))) => hmass z)
  have hsum : (∑ _z : Box S L k,C) =
      (((k+1)^((vertices S L).card-1):ℕ):ℝ)*C := by
    rw [Finset.sum_const,Finset.card_univ,box_card,nsmul_eq_mul]
  rw [hsum] at hh
  exact hh.trans (box_mass_le_success S L t k hL ht.le)

/-- Matching lower bound along every sufficiently large multiple of the
truth's genome length, for every branching support graph. -/
theorem branching_lower_multiples (S : Genome α) (L : ℕ) (hL : 2≤L)
    (hd : 0<excess S L) :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℕ, 2≤t →
      C*((S.len*t:ℕ):ℝ)^(-(excess S L:ℝ)/2) ≤ successProb S L (S.len*t) := by
  let v := (vertices S L).card
  let m := (edges S L).card
  let a : ℝ := (v-1:ℕ)/2
  let b : ℝ := (1-(m:ℝ))/2
  let A := Real.exp (lowerConstant (edges S L) (circularReadPMF S L) S.len)
  have hv : 1≤v := Finset.card_pos.mpr ⟨root S L,root_mem S L⟩
  have hmv : v ≤ m := by
    change 0 < m-v at hd
    omega
  have hG : 0<(S.len:ℝ) := by exact_mod_cast S.len_pos
  refine ⟨A*(S.len:ℝ)^(-a),mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hG _),?_⟩
  intro t ht
  let k := t.sqrt
  have hsq : k*k ≤ t := Nat.sqrt_le t
  have hkt : k < t := Nat.sqrt_lt.mpr (by nlinarith)
  have h := box_lower_bound S L t k hL hkt hsq
  have htr : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hn : 0<((S.len*t:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos S.len_pos (show 0<t by omega)
  have hsqrt : Real.sqrt (t:ℝ) ≤ ((k+1:ℕ):ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast (show t ≤ (k+1)^2 from by rw [pow_two]; exact (Nat.lt_succ_sqrt t).le)
  have hbox : (t:ℝ)^a ≤ (((k+1)^((vertices S L).card-1):ℕ):ℝ) := by
    rw [Nat.cast_pow]
    have hp := pow_le_pow_left₀ (Real.sqrt_nonneg (t:ℝ)) hsqrt (v-1)
    have he : Real.sqrt (t:ℝ)^(v-1) = (t:ℝ)^a := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul htr.le]
      congr 1
      unfold a
      ring
    rw [he] at hp
    exact hp
  have hsplit : (t:ℝ)^a = ((S.len*t:ℕ):ℝ)^a * (S.len:ℝ)^(-a) := by
    push_cast
    rw [Real.mul_rpow hG.le htr.le,Real.rpow_neg hG.le]
    have he := Real.rpow_pos_of_pos hG a
    field_simp
  have hexp : a+b=-(excess S L:ℝ)/2 := by
    dsimp [a,b]
    change ((v-1:ℕ):ℝ)/2+(1-(m:ℝ))/2 = -((m-v:ℕ):ℝ)/2
    rw [Nat.cast_sub hv,Nat.cast_sub hmv]
    push_cast
    ring
  calc
    _ = (t:ℝ)^a*(A*((S.len*t:ℕ):ℝ)^b) := by
      rw [← hexp,Real.rpow_add hn,hsplit]
      ring
    _ ≤ (((k+1)^((vertices S L).card-1):ℕ):ℝ)*(A*((S.len*t:ℕ):ℝ)^b) :=
      mul_le_mul_of_nonneg_right hbox (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hn.le _))
    _ ≤ _ := h

#print axioms branching_lower_multiples
#print axioms box_lower_bound
#print axioms profile_injective
#print axioms profile_max
#print axioms profile_total_on
end AssemblyP1.BranchingPotentialBox
