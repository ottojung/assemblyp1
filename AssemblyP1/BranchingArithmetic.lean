import AssemblyP1.BranchingPotentialBox
import AssemblyP1.BalancedSampleAttainment
import Mathlib.GroupTheory.Archimedean

/-! The allowed stationary integer totals form a subgroup of the integers.
Every total in this subgroup is realized by successful count profiles after
adding sufficiently many copies of the true spectrum. -/
namespace AssemblyP1.BranchingArithmetic
open SourceFaithfulIs ExactReadLikelihood OrientedRigidity PopulationReduction
open UnrestrictedRationalRealization UnrestrictedPotentialCertificate
open UnrestrictedBranchingRate BranchingPotentialBox
open FiniteReadRecovery FiniteReadRecoveryGenome CountTupleFibre MultinomialLocalLower
open scoped Classical BigOperators
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Signed count vectors satisfying the support-edge potential equalities,
with no sign constraints or off-support inequalities yet. -/
def stationaryTotals (S : Genome α) (L : ℕ) : AddSubgroup ℤ where
  carrier := {n | ∃ x : (Fin L → α) → ℤ, ∃ φ : (Fin (L-1) → α) → ℚ,
    (∑ e,x e)=n ∧
    (∀ e, readMass S L e=0 → x e=0) ∧
    (∀ e, 0<readMass S L e →
      φ (winSuffix e)-φ (winPrefix e) = (n:ℚ)-(x e:ℚ)/readMass S L e)}
  zero_mem' := by
    refine ⟨fun _ => 0,fun _ => 0,by simp,by simp,?_⟩
    intro e _
    simp
  add_mem' := by
    intro a b ha hb
    obtain ⟨x,φ,hx,hxz,hφ⟩ := ha
    obtain ⟨y,ψ,hy,hyz,hψ⟩ := hb
    refine ⟨fun e => x e+y e,fun v => φ v+ψ v,?_,?_,?_⟩
    · rw [Finset.sum_add_distrib,hx,hy]
    · intro e h; simp [hxz e h,hyz e h]
    · intro e h
      push_cast
      rw [add_div]
      linarith [hφ e h,hψ e h]
  neg_mem' := by
    intro a ha
    obtain ⟨x,φ,hx,hxz,hφ⟩ := ha
    refine ⟨fun e => -x e,fun v => -φ v,?_,?_,?_⟩
    · rw [Finset.sum_neg_distrib,hx]
    · intro e h; simp [hxz e h]
    · intro e h
      push_cast
      rw [neg_div]
      linarith [hφ e h]

theorem length_mem (S : Genome α) (L : ℕ) :
    (S.len:ℤ) ∈ stationaryTotals S L := by
  refine ⟨fun e => readCount S L e,fun _ => 0,?_,?_,?_⟩
  · change (∑ e,(readCount S L e:ℤ)) = (S.len:ℤ)
    exact_mod_cast PopulationReduction.spec_sum_total (L:=L) S.len_pos S.sym
  · intro e h
    unfold readMass at h
    have hG : (S.len:ℚ)≠0 := by exact_mod_cast S.len_pos.ne'
    have hz : (readCount S L e:ℚ)=0 := (div_eq_zero_iff.mp h).resolve_right hG
    change (readCount S L e:ℤ)=0
    exact_mod_cast hz
  · intro e h
    have hG : (S.len:ℚ)≠0 := by exact_mod_cast S.len_pos.ne'
    have hc : (readCount S L e:ℚ)≠0 := by
      intro hz; simp [readMass,hz] at h
    unfold readMass
    push_cast
    field_simp
    ring

/-- The integer subgroup has a positive generator dividing the true length. -/
theorem exists_period (S : Genome α) (L : ℕ) :
    ∃ a : ℕ, 0<a ∧ a∣S.len ∧ ∀ n : ℕ,
      (n:ℤ) ∈ stationaryTotals S L ↔ a∣n := by
  obtain ⟨b,hb⟩ := Int.subgroup_cyclic (stationaryTotals S L)
  rw [← AddSubgroup.zmultiples_eq_closure,← Int.zmultiples_natAbs] at hb
  have hlen := length_mem S L
  rw [hb,Int.mem_zmultiples_iff,Int.natCast_dvd_natCast] at hlen
  refine ⟨b.natAbs,?_,hlen,?_⟩
  · exact Nat.pos_of_dvd_of_pos hlen S.len_pos
  · intro n
    rw [hb,Int.mem_zmultiples_iff,Int.natCast_dvd_natCast]

/-- A positive maximality probability forces the integer stationarity condition. -/
theorem positive_implies_stationary (S : Genome α) (L n : ℕ) (hL : 2≤L)
    (h : 0<successProb S L n) : (n:ℤ) ∈ stationaryTotals S L := by
  classical
  have hex : ∃ r : Fin n → Fin L → α, ∀ D : Genome α,
      iidLikelihood D L n r ≤ iidLikelihood S L n r := by
    by_contra hh
    have hno (r : Fin n → Fin L → α) : ¬ (∀ D : Genome α, iidLikelihood D L n r ≤ iidLikelihood S L n r) := fun hr => hh ⟨r,hr⟩
    unfold successProb eventProb at h
    simp [hno] at h
  obtain ⟨r,hr⟩ := hex
  obtain ⟨hp,φ,hφ⟩ := potential_certificate_of_max S L n (by omega) r hr
  refine ⟨fun e => observedCount r e,φ,?_,?_,?_⟩
  · change (∑ e,(observedCount r e:ℤ))=(n:ℤ)
    exact_mod_cast BalancedSampleAttainment.observedCount_sum L n r
  · intro e hz
    have hzero : observedCount r e=0 := by
      by_contra hn
      have ⟨i,hi⟩ := (observed_pos_iff L n r e).mp (Nat.pos_of_ne_zero hn)
      have hh := hp i
      rw [hi,hz] at hh
      exact (lt_irrefl 0) hh
    change (observedCount r e:ℤ)=0
    exact_mod_cast hzero
  · intro e he
    simpa [edgeCost] using (hφ e).2 he

/-- Every admissible signed seed becomes a genuine successful sample-count
profile after adding sufficiently many copies of the true spectrum. -/
theorem stationary_seed_eventually_positive (S : Genome α) (L r : ℕ)
    (hL : 2≤L) (h : (r:ℤ) ∈ stationaryTotals S L) :
    ∃ T : ℕ, ∀ t : ℕ, T≤t → 0<successProb S L (r+S.len*t) := by
  classical
  obtain ⟨x,φ,hx,hxz,hφ⟩ := h
  let B : ℕ := Finset.univ.sup (fun e => (x e).natAbs)
  let A : ℕ := Finset.univ.sup (fun v => ⌈|φ v|⌉₊)
  have hB (e : Fin L → α) : (x e).natAbs≤B := Finset.le_sup (f:=fun e => (x e).natAbs) (Finset.mem_univ e)
  have hA (v : Fin (L-1) → α) : |φ v|≤(A:ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Finset.le_sup (f:=fun v => ⌈|φ v|⌉₊) (Finset.mem_univ v) : ⌈|φ v|⌉₊≤A))
  refine ⟨B+2*A,fun t ht => ?_⟩
  let n := r+S.len*t
  let y : (Fin L → α) → ℕ := fun e => ((t:ℤ)*(readCount S L e:ℤ)+x e).toNat
  have hG : 0<(S.len:ℚ) := by exact_mod_cast S.len_pos
  have htB : B≤t := by omega
  have htA : 2*A≤t := by omega
  have hnonneg (e : Fin L → α) : 0≤(t:ℤ)*(readCount S L e:ℤ)+x e := by
    by_cases he : 0<readMass S L e
    · have hc : 0<readCount S L e := by
        by_contra hn
        simp [readMass,Nat.eq_zero_of_not_pos hn] at he
      have hb : (x e).natAbs≤t := (hB e).trans htB
      have hlo : -(t:ℤ)≤x e := by
        have ha := Int.le_natAbs (a:=-x e)
        simp only [Int.natAbs_neg] at ha
        omega
      have hc' : (1:ℤ)≤readCount S L e := by exact_mod_cast hc
      nlinarith
    · have hz : readMass S L e=0 := le_antisymm (le_of_not_gt he) ((readMass_law S L).1 e)
      rw [hxz e hz]
      positivity
  have hy (e : Fin L → α) : (y e:ℤ)=(t:ℤ)*(readCount S L e:ℤ)+x e :=
    Int.toNat_of_nonneg (hnonneg e)
  have hyq (e : Fin L → α) : (y e:ℚ)=(t:ℚ)*(readCount S L e:ℚ)+(x e:ℚ) := by
    exact_mod_cast hy e
  have hzero (e : Fin L → α) (he : e∉edges S L) : y e=0 := by
    have hc : readCount S L e=0 := Nat.eq_zero_of_not_pos (fun hp => he ((readCount_pos_iff S L e).mp hp))
    have hz : readMass S L e=0 := by simp [readMass,hc]
    simp [y,hc,hxz e hz]
  have hsum : ∑ e,y e=n := by
    have hc : ∑ e,(readCount S L e:ℤ)=(S.len:ℤ) := by
      exact_mod_cast PopulationReduction.spec_sum_total (L:=L) S.len_pos S.sym
    have hR : ∑ e,(y e:ℤ)=(n:ℤ) := by
      simp_rw [hy]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,hc,hx]
      simp [n,mul_comm,add_comm]
    exact_mod_cast hR
  have hson : ∑ e∈edges S L,y e=n := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ _) (fun e _ he => hzero e he)
  have hmax (w : Fin n → Fin L → α) (hw : ∀ e,count w e=y e) :
      ∀ D : Genome α,iidLikelihood D L n w ≤ iidLikelihood S L n w := by
    have hobs (e : Fin L → α) : observedCount w e=y e := (count_eq_observed w e).symm.trans (hw e)
    apply (unrestricted_max_iff_potential S L n (by omega) w).mpr
    refine ⟨?_,φ,?_⟩
    · intro i
      have hpos := (observed_pos_iff L n w (w i)).mpr ⟨i,rfl⟩
      rw [hobs] at hpos
      have he : w i∈edges S L := by
        by_contra hn
        rw [hzero _ hn] at hpos
        omega
      exact ((readMass_support S L).1 _).mp he
    · intro e
      by_cases he : 0<readMass S L e
      · have hc : (readCount S L e:ℚ)≠0 := by
          intro hz; simp [readMass,hz] at he
        have hh : edgeCost S L n w e=(r:ℚ)-(x e:ℚ)/readMass S L e := by
          unfold edgeCost
          rw [hobs,hyq]
          unfold readMass
          simp only [n,Nat.cast_add,Nat.cast_mul]
          field_simp
          ring
        rw [hh]
        have hφ' := hφ e he
        push_cast at hφ'
        exact ⟨hφ'.le,fun _ => hφ'⟩
      · have hz : readMass S L e=0 := le_antisymm (le_of_not_gt he) ((readMass_law S L).1 e)
        unfold edgeCost
        rw [hz,div_zero,sub_zero]
        have ha := abs_le.mp (hA (winSuffix e))
        have hb := abs_le.mp (hA (winPrefix e))
        have htA' : (2:ℚ)*A≤t := by exact_mod_cast htA
        have hG' : (1:ℚ)≤S.len := by exact_mod_cast S.len_pos
        have hn : (t:ℚ)≤(n:ℚ) := by
          simp only [n,Nat.cast_add,Nat.cast_mul]
          nlinarith
        exact ⟨by linarith,fun hp => False.elim ((lt_irrefl (0:ℚ)) hp)⟩
  have hmass : 0<eventProb (circularReadPMF S L) n (fun w => ∀ e,count w e=y e) := by
    rw [count_event_probability_on (edges S L) _ _ _ hson hzero]
    unfold typeMass
    apply mul_pos
    · positivity
    · exact Finset.prod_pos (fun e he => pow_pos (pmf_positive_on S L e he) _)
  apply hmass.trans_le
  unfold eventProb successProb
  apply Finset.sum_le_sum
  intro w _
  split_ifs with hyes hsuccess
  · rfl
  · exact False.elim (hsuccess (hmax w hyes))
  · exact tupleLikelihood_nonneg _ _ _ (circularReadPMF_isPmf S L).1
  · rfl

/-- There is an exact eventual arithmetic period: off its multiples
maximality probability is zero at every sample size, and on its multiples
it is positive from some finite threshold onward. -/
theorem eventual_arithmetic_admissibility (S : Genome α) (L : ℕ)
    (hL : 2≤L) :
    ∃ a N : ℕ, 0<a ∧ a∣S.len ∧
      (∀ n : ℕ, ¬ a∣n → successProb S L n=0) ∧
      (∀ n : ℕ, N≤n → (0<successProb S L n ↔ a∣n)) := by
  classical
  obtain ⟨a,ha,haG,hperiod⟩ := exists_period S L
  have hres (r : Fin S.len) : ∃ T : ℕ, ∀ t : ℕ, T≤t →
      a∣r.val → 0<successProb S L (r.val+S.len*t) := by
    by_cases hr : a∣r.val
    · obtain ⟨T,hT⟩ := stationary_seed_eventually_positive S L r.val hL ((hperiod _).mpr hr)
      exact ⟨T,fun t ht _ => hT t ht⟩
    · exact ⟨0,fun _ _ h => False.elim (hr h)⟩
  choose T hT using hres
  let B : ℕ := Finset.univ.sup T
  refine ⟨a,S.len*B,ha,haG,?_,?_⟩
  · intro n hn
    apply le_antisymm _ (successProb_nonneg S L n)
    by_contra! hp
    exact hn ((hperiod n).mp (positive_implies_stationary S L n hL hp))
  · intro n hn
    constructor
    · intro hp
      exact (hperiod n).mp (positive_implies_stationary S L n hL hp)
    · intro hd
      let r : Fin S.len := ⟨n%S.len,Nat.mod_lt _ S.len_pos⟩
      have hr : a∣r.val := by
        change a∣n%S.len
        have hsub : n%S.len=n-S.len*(n/S.len) := by have h := Nat.mod_add_div n S.len; omega
        rw [hsub]
        exact Nat.dvd_sub hd (dvd_mul_of_dvd_left haG _)
      have hB : T r≤B := Finset.le_sup (f:=T) (Finset.mem_univ r)
      have hdiv : B≤n/S.len := (Nat.le_div_iff_mul_le S.len_pos).mpr (by simpa [mul_comm] using hn)
      have hp := hT r (n/S.len) (hB.trans hdiv) hr
      change 0<successProb S L (n%S.len+S.len*(n/S.len)) at hp
      rwa [Nat.mod_add_div] at hp

/-- Concatenating two successful independent samples is successful,
because all candidate likelihoods multiply. -/
theorem success_supermultiplicative (S : Genome α) (L m n : ℕ) :
    successProb S L m * successProb S L n ≤ successProb S L (m+n) := by
  classical
  let W := Fin L → α
  let F : (Fin m → W) × (Fin n → W) ≃ (Fin (m+n) → W) :=
    { toFun := fun z => Fin.append z.1 z.2
      invFun := fun r => (fun i => r (Fin.castAdd n i),fun i => r (Fin.natAdd m i))
      left_inv := by intro z; ext i <;> simp
      right_inv := by
        intro r; funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }
  let P (k : ℕ) (r : Fin k → W) := ∀ D : Genome α, iidLikelihood D L k r ≤ iidLikelihood S L k r
  let q := circularReadPMF S L
  have hsplit (x : Fin m → W) (y : Fin n → W) :
      tupleLikelihood q (m+n) (Fin.append x y)=tupleLikelihood q m x * tupleLikelihood q n y := by
    unfold tupleLikelihood
    rw [Fin.prod_univ_add]
    simp
  have hsplit' (D : Genome α) (x : Fin m → W) (y : Fin n → W) :
      iidLikelihood D L (m+n) (Fin.append x y)=iidLikelihood D L m x * iidLikelihood D L n y := by
    unfold iidLikelihood
    rw [Fin.prod_univ_add]
    simp
  have hcat (x : Fin m → W) (y : Fin n → W) (hx : P m x) (hy : P n y) :
      P (m+n) (Fin.append x y) := by
    intro D
    rw [hsplit',hsplit']
    exact mul_le_mul (hx D) (hy D)
      (Finset.prod_nonneg (fun i _ => (readMass_law D L).1 (y i)))
      (Finset.prod_nonneg (fun i _ => (readMass_law S L).1 (x i)))
  unfold successProb eventProb
  change (∑ x : Fin m → W, if P m x then tupleLikelihood q m x else 0) *
    (∑ y : Fin n → W, if P n y then tupleLikelihood q n y else 0) ≤
    ∑ z : Fin (m+n) → W, if P (m+n) z then tupleLikelihood q (m+n) z else 0
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun z : (Fin m → W) × (Fin n → W) =>
    (if P m z.1 then tupleLikelihood q m z.1 else 0) *
    (if P n z.2 then tupleLikelihood q n z.2 else 0))]
  rw [← F.sum_comp (fun z => if P (m+n) z then tupleLikelihood q (m+n) z else 0)]
  apply Finset.sum_le_sum
  rintro ⟨x,y⟩ _
  change (if P m x then tupleLikelihood q m x else 0) *
    (if P n y then tupleLikelihood q n y else 0) ≤
    if P (m+n) (Fin.append x y) then tupleLikelihood q (m+n) (Fin.append x y) else 0
  by_cases hx : P m x
  · by_cases hy : P n y
    · simp [hx,hy,hcat x y hx hy,hsplit]
    · simp only [hx,hy,ite_true,ite_false,mul_zero]
      split_ifs
      · exact tupleLikelihood_nonneg _ _ _ (circularReadPMF_isPmf S L).1
      · rfl
  · simp only [hx,ite_false,zero_mul]
    split_ifs
    · exact tupleLikelihood_nonneg _ _ _ (circularReadPMF_isPmf S L).1
    · rfl

/-- On every sufficiently large admissible sample size the sharp exponent
is attained. A fixed successful prefix in each admissible residue class
transfers the multiples-of-length lower bound by supermultiplicativity. -/
theorem branching_sharp_admissible (S : Genome α) (L : ℕ)
    (hL : 2≤L) (hd : 0<excess S L) :
    ∃ a N : ℕ, ∃ c C : ℝ, 0<a ∧ a∣S.len ∧ 0<c ∧ 0<C ∧
      (∀ n : ℕ, ¬ a∣n → successProb S L n=0) ∧
      (∀ n : ℕ, N≤n → a∣n →
        c*(n:ℝ)^(-(excess S L:ℝ)/2) ≤ successProb S L n ∧
        successProb S L n ≤ C*(n:ℝ)^(-(excess S L:ℝ)/2)) := by
  classical
  obtain ⟨a,ha,haG,hperiod⟩ := exists_period S L
  obtain ⟨c,hc,hlo⟩ := branching_lower_multiples S L hL hd
  obtain ⟨C,hC,hhi⟩ := unrestricted_branching_rate_bound S L hL hd
  have hres (r : Fin S.len) : ∃ T : ℕ, a∣r.val →
      0<successProb S L (r.val+S.len*T) := by
    by_cases hr : a∣r.val
    · obtain ⟨T,hT⟩ := stationary_seed_eventually_positive S L r.val hL ((hperiod _).mpr hr)
      exact ⟨T,fun _ => hT T le_rfl⟩
    · exact ⟨0,fun h => False.elim (hr h)⟩
  choose T hT using hres
  let B := Finset.univ.sup T
  let f : Fin S.len → ℝ := fun r => if a∣r.val then successProb S L (r.val+S.len*T r) else 1
  have hf (r : Fin S.len) : 0<f r := by
    dsimp [f]
    split_ifs with hr
    · exact hT r hr
    · norm_num
  let s : Finset ℝ := Finset.univ.image f
  have hs : s.Nonempty := ⟨f ⟨0,S.len_pos⟩,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  let b := s.min' hs
  have hb : 0<b := by
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
    change f r=b at hr
    rw [← hr]; exact hf r
  refine ⟨a,S.len*(B+2),b*c,C,ha,haG,mul_pos hb hc,hC,?_,?_⟩
  · intro n hn
    apply le_antisymm _ (successProb_nonneg S L n)
    by_contra! hp
    exact hn ((hperiod n).mp (positive_implies_stationary S L n hL hp))
  · intro n hn han
    let r : Fin S.len := ⟨n%S.len,Nat.mod_lt _ S.len_pos⟩
    have hr : a∣r.val := by
      change a∣n%S.len
      have hsub : n%S.len=n-S.len*(n/S.len) := by have h := Nat.mod_add_div n S.len; omega
      rw [hsub]
      exact Nat.dvd_sub han (dvd_mul_of_dvd_left haG _)
    have hB : T r≤B := Finset.le_sup (f:=T) (Finset.mem_univ r)
    have hdiv : B+2≤n/S.len := (Nat.le_div_iff_mul_le S.len_pos).mpr (by simpa [mul_comm] using hn)
    let t := n/S.len-T r
    let m := r.val+S.len*T r
    have ht : 2≤t := by dsimp [t]; omega
    have heq : m+S.len*t=n := by
      change n%S.len+S.len*T r+S.len*(n/S.len-T r)=n
      rw [Nat.mul_sub_left_distrib]
      have hmul := Nat.mul_le_mul_left S.len (show T r≤n/S.len by omega)
      have hmod := Nat.mod_add_div n S.len
      omega
    have hpos : 0<S.len*t := Nat.mul_pos S.len_pos (by omega)
    have hpn : 0<n := by omega
    have hbm : b ≤ successProb S L m := by
      have h := Finset.min'_le s (f r) (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩)
      simpa [f,hr,m] using h
    have hpow : (n:ℝ)^(-(excess S L:ℝ)/2) ≤
        ((S.len*t:ℕ):ℝ)^(-(excess S L:ℝ)/2) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hpos)
        (by exact_mod_cast (show S.len*t≤n by omega)) (by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
    refine ⟨?_,hhi n hpn⟩
    calc
      _ = b*(c*(n:ℝ)^(-(excess S L:ℝ)/2)) := by ring
      _ ≤ successProb S L m * successProb S L (S.len*t) :=
        mul_le_mul hbm ((mul_le_mul_of_nonneg_left hpow hc.le).trans (hlo t ht))
          (mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _))
          (successProb_nonneg S L m)
      _ ≤ _ := by rw [← heq]; exact success_supermultiplicative S L m (S.len*t)

#print axioms branching_sharp_admissible
#print axioms success_supermultiplicative
#print axioms eventual_arithmetic_admissibility
#print axioms stationary_seed_eventually_positive
#print axioms exists_period
#print axioms positive_implies_stationary
end AssemblyP1.BranchingArithmetic
