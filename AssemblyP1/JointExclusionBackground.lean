import AssemblyP1.NoisyRecovery
import AssemblyP1.AssemblyMinimax

/-! A short background circle dominates the all-A loop under exclusion
noise. The construction is uniform in L, not a fixed-length census. -/
namespace AssemblyP1.JointExclusionBackground

open Finset SourceFaithfulIs ResearchQuestions ResearchPopulation
open FiniteReadRecoveryGenome FiniteReadRecovery NoisyReadModel
open scoped Classical BigOperators

def background (L : ℕ) (hL : 2≤L) : DNAGenome :=
  ⟨2*L-1,by omega,fun i => if i.val=0 then 1 else if i.val=L then 2 else 0⟩

@[simp] theorem background_len (L : ℕ) (hL : 2≤L) :
    (background L hL).len=2*L-1 := rfl

/-- Noisy uniform-start law written as a sum over actual placements. -/
theorem noisy_start_average (ε : ℝ) (S : DNAGenome) (L : ℕ) (y : DNARead L) :
    noisyLaw ε S L y =
      (∑ r : Fin S.len, readChannel ε (S.window L r) y)/(S.len:ℝ) := by
  unfold noisyLaw readLaw transform circularReadPMF
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  simp [ite_mul]
  ring

theorem exclusion_compatible {L : ℕ} (x y : DNARead L) (h : ∀ i, x i≠y i) :
    readChannel 1 x y=(1/3:ℝ)^L := by
  unfold readChannel
  simp [baseChannel,h]

def Cstart (L : ℕ) (hL : 2≤L) (j : Fin (L-2)) :
    Fin (background L hL).len := ⟨2*L-1-(j.val+1),by simp; omega⟩

def Gstart (L : ℕ) (hL : 2≤L) (j : Fin (L-2)) :
    Fin (background L hL).len := ⟨L-(j.val+1),by simp; omega⟩

theorem Cwindow (L : ℕ) (hL : 2≤L) (j : Fin (L-2)) (i : Fin L) :
    (background L hL).window L (Cstart L hL j) i =
      if i.val=j.val+1 then 1 else 0 := by
  change (if (2*L-1-(j.val+1)+i.val)%(2*L-1)=0 then (1:DNA)
    else if (2*L-1-(j.val+1)+i.val)%(2*L-1)=L then 2 else 0)=_
  rcases lt_trichotomy i.val (j.val+1) with h|h|h
  · have hm : (2*L-1-(j.val+1)+i.val)%(2*L-1)=2*L-1-(j.val+1)+i.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm]
    have h0 : 2*L-1-(j.val+1)+i.val≠0 := by omega
    have h1 : 2*L-1-(j.val+1)+i.val≠L := by omega
    rw [ite_eq_right h0,ite_eq_right h1,ite_eq_right (ne_of_lt h)]
  · have hm : 2*L-1-(j.val+1)+i.val=2*L-1 := by omega
    rw [hm,Nat.mod_self,ite_eq_left rfl,ite_eq_left h]
  · have hm : 2*L-1-(j.val+1)+i.val=(i.val-(j.val+1))+(2*L-1) := by omega
    rw [hm,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have h0 : i.val-(j.val+1)≠0 := by omega
    have h1 : i.val-(j.val+1)≠L := by omega
    simp [h0,h1,ne_of_gt h]

theorem Gwindow (L : ℕ) (hL : 2≤L) (j : Fin (L-2)) (i : Fin L) :
    (background L hL).window L (Gstart L hL j) i =
      if i.val=j.val+1 then 2 else 0 := by
  change (if (L-(j.val+1)+i.val)%(2*L-1)=0 then (1:DNA)
    else if (L-(j.val+1)+i.val)%(2*L-1)=L then 2 else 0)=_
  rw [Nat.mod_eq_of_lt (by omega)]
  have h0 : L-(j.val+1)+i.val≠0 := by omega
  have h1 : L-(j.val+1)+i.val=L ↔ i.val=j.val+1 := by omega
  rw [ite_eq_right h0]
  simp only [h1]

def internalStart (L : ℕ) (hL : 2≤L) (y : DNARead L) (j : Fin (L-2)) :
    Fin (background L hL).len :=
  if y ⟨j.val+1,by omega⟩=1 then Gstart L hL j else Cstart L hL j

theorem internal_injective (L : ℕ) (hL : 2≤L) (y : DNARead L) :
    Function.Injective (internalStart L hL y) := by
  intro j k h
  unfold internalStart at h
  split at h <;> split at h <;>
    have hv := congrArg Fin.val h <;>
    simp only [Cstart,Gstart] at hv <;>
    first | exact Fin.ext (by omega) | omega

theorem internal_compatible (L : ℕ) (hL : 2≤L) (y : DNARead L)
    (hy : ∀ i, y i≠0) (j : Fin (L-2)) :
    readChannel 1 ((background L hL).window L (internalStart L hL y j)) y
      =(1/3:ℝ)^L := by
  apply exclusion_compatible
  intro i
  unfold internalStart
  split
  · next hc =>
    rw [Gwindow]
    split
    · next he =>
      have hi : i=(⟨j.val+1,by omega⟩:Fin L) := Fin.ext he
      rw [hi,hc]
      decide
    · exact Ne.symm (hy i)
  · next hc =>
    rw [Cwindow]
    split
    · next he =>
      have hi : i=(⟨j.val+1,by omega⟩:Fin L) := Fin.ext he
      rw [hi]
      exact Ne.symm hc
    · exact Ne.symm (hy i)

def boundaryStart (L : ℕ) (hL : 2≤L) (y : DNARead L) :
    Fin (background L hL).len :=
  if y ⟨0,by omega⟩≠1 then ⟨0,by simp; omega⟩
  else if y ⟨L-1,by omega⟩≠2 then ⟨1,by simp; omega⟩
  else ⟨L,by simp; omega⟩

theorem boundary_disjoint (L : ℕ) (hL : 2≤L) (y : DNARead L) (j : Fin (L-2)) :
    boundaryStart L hL y≠internalStart L hL y j := by
  intro h
  unfold boundaryStart internalStart at h
  split at h
  · split at h <;> have hv:=congrArg Fin.val h <;> simp only [Cstart,Gstart] at hv <;> omega
  · split at h <;> split at h <;> have hv:=congrArg Fin.val h <;>
      simp only [Cstart,Gstart] at hv <;> omega

theorem boundary_compatible (L : ℕ) (hL : 2≤L) (y : DNARead L) (hy : ∀ i, y i≠0) :
    readChannel 1 ((background L hL).window L (boundaryStart L hL y)) y
      =(1/3:ℝ)^L := by
  apply exclusion_compatible
  intro i
  unfold boundaryStart
  split
  · next h =>
    change (if (0+i.val)%(2*L-1)=0 then (1:DNA)
      else if (0+i.val)%(2*L-1)=L then 2 else 0)≠y i
    rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    split
    · next hi =>
      have h' : i=(⟨0,by omega⟩:Fin L) := Fin.ext hi
      rw [h']
      exact Ne.symm h
    · have hi : i.val≠L := by omega
      simp [hi,Ne.symm (hy i)]
  · next h =>
    split
    · next h' =>
      change (if (1+i.val)%(2*L-1)=0 then (1:DNA)
        else if (1+i.val)%(2*L-1)=L then 2 else 0)≠y i
      rw [Nat.mod_eq_of_lt (by omega)]
      have hz : 1+i.val≠0 := by omega
      rw [ite_eq_right hz]
      split
      · next hi =>
        have hh : i=(⟨L-1,by omega⟩:Fin L) := Fin.ext (by change i.val=L-1; omega)
        rw [hh]
        exact Ne.symm h'
      · exact Ne.symm (hy i)
    · next h' =>
      have h0 : y ⟨0,by omega⟩=1 := by simpa using h
      have hlast : y ⟨L-1,by omega⟩=2 := by simpa using h'
      change (if (L+i.val)%(2*L-1)=0 then (1:DNA)
        else if (L+i.val)%(2*L-1)=L then 2 else 0)≠y i
      by_cases hi : i.val=L-1
      · have hh : i=(⟨L-1,by omega⟩:Fin L) := Fin.ext hi
        have hm : L+i.val=2*L-1 := by omega
        rw [hm,Nat.mod_self,ite_eq_left rfl,hh,hlast]
        decide
      · rw [Nat.mod_eq_of_lt (by omega)]
        have hz : L+i.val≠0 := by omega
        rw [ite_eq_right hz]
        split
        · next he =>
          have hh : i=(⟨0,by omega⟩:Fin L) := Fin.ext (by change i.val=0; omega)
          rw [hh,h0]
          decide
        · exact Ne.symm (hy i)

/-- There are at least L-1 compatible background starts for every
output avoiding A. In fact the boundary contributes one extra
compatible start beyond the internal-position argument. -/
theorem background_mass_lower (L : ℕ) (hL : 2≤L) (y : DNARead L) (hy : ∀ i, y i≠0) :
    ((L-1:ℕ):ℝ)/(2*L-1:ℕ)*(1/3:ℝ)^L ≤ noisyLaw 1 (background L hL) L y := by
  let S := background L hL
  let R := (Finset.univ : Finset (Fin (L-2))).image (internalStart L hL y)
  let b := boundaryStart L hL y
  have hb : b∉R := by
    intro h
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    exact boundary_disjoint L hL y j hj.symm
  have hc : R.card=L-2 := by
    dsimp [R]
    have hh := Finset.card_image_of_injective (Finset.univ : Finset (Fin (L-2))) (internal_injective L hL y)
    simpa using hh
  have hmass : ∀ r∈insert b R, readChannel 1 (S.window L r) y=(1/3:ℝ)^L := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact boundary_compatible L hL y hy
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
      exact internal_compatible L hL y hy j
  have hs : (∑ r∈insert b R, readChannel 1 (S.window L r) y)
      ≤ ∑ r : Fin S.len, readChannel 1 (S.window L r) y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun r _ _ => Finset.prod_nonneg (fun i _ => baseChannel_nonneg 1 (by norm_num) (by norm_num) _ _))
  have he : (∑ r∈insert b R, readChannel 1 (S.window L r) y)
      =((L-1:ℕ):ℝ)*(1/3:ℝ)^L := by
    rw [Finset.sum_congr rfl hmass,Finset.sum_const,Finset.card_insert_of_notMem hb,hc]
    have hh : L-2+1=L-1 := by omega
    rw [hh,nsmul_eq_mul]
  rw [he] at hs
  rw [noisy_start_average]
  change _ ≤ (∑ r : Fin S.len, readChannel 1 (S.window L r) y)/((2*L-1:ℕ):ℝ)
  have hP : (0:ℝ)<((2*L-1:ℕ):ℝ) := by exact_mod_cast (show 0<2*L-1 by omega)
  exact (by rw [div_mul_eq_mul_div] : ((L-1:ℕ):ℝ)/(2*L-1:ℕ)*(1/3:ℝ)^L =
    (((L-1:ℕ):ℝ)*(1/3:ℝ)^L)/(2*L-1:ℕ)).le.trans
      (div_le_div_of_nonneg_right hs hP.le)

/-- The single added all-A loop has noisy law at most three times that
of the short background, including zeros in the exclusion channel. -/
theorem loop_dominated (L : ℕ) (hL : 2≤L) (y : DNARead L) :
    readChannel 1 (fun _ : Fin L => (0:DNA)) y ≤
      3*noisyLaw 1 (background L hL) L y := by
  by_cases hy : ∀ i, y i≠0
  · rw [exclusion_compatible _ _ (fun i => Ne.symm (hy i))]
    have h := background_mass_lower L hL y hy
    have hP : (0:ℝ)<((2*L-1:ℕ):ℝ) := by exact_mod_cast (show 0<2*L-1 by omega)
    have hr : (1:ℝ)≤3*(((L-1:ℕ):ℝ)/(2*L-1:ℕ)) := by
      have hN : 2*L-1≤3*(L-1) := by omega
      have hR : ((2*L-1:ℕ):ℝ)≤3*((L-1:ℕ):ℝ) := by exact_mod_cast hN
      rw [← mul_div_assoc,le_div_iff₀ hP]
      simpa using hR
    have hh := mul_le_mul_of_nonneg_right hr (by positivity : 0≤(1/3:ℝ)^L)
    nlinarith [h,hh]
  · push Not at hy
    obtain ⟨i,hi⟩ := hy
    have hz : readChannel 1 (fun _ : Fin L => (0:DNA)) y=0 := by
      unfold readChannel
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [baseChannel,hi]
    rw [hz]
    exact mul_nonneg (by norm_num) ((noisyLaw_isPmf 1 (by norm_num) (by norm_num) _ _).1 y)

/-- All length-(L-1) vertices in the two-marker background are distinct. -/
theorem background_prefix_injective (L : ℕ) (hL : 2≤L) :
    Function.Injective ((background L hL).window (L-1)) := by
  let P := 2*L-1
  have hP : 0<P := by dsimp [P]; omega
  have hmod (r s i : ℕ) (hr : r<P) (hs : s<P) (hi : i<L-1)
      (h : (r+i)%P=(s+i)%P) : r=s := by
    have hiP : i<P := by dsimp [P] at *; omega
    have hnorm (x : ℕ) (hx : x<P) : (x+i)%P =
        if x+i<P then x+i else x+i-P := by
      split
      · exact Nat.mod_eq_of_lt (by assumption)
      · rw [show x+i=(x+i-P)+P by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        omega
    rw [hnorm r hr,hnorm s hs] at h
    split at h <;> split at h <;> omega
  have hmarker (r : Fin (background L hL).len) (hr : r.val≠1) :
      ∃ i : Fin (L-1), (background L hL).window (L-1) r i≠0 := by
    have hrlt : r.val<P := r.isLt
    by_cases hz : r.val=0
    · refine ⟨⟨0,by omega⟩,?_⟩
      change (if (r.val+0)%P=0 then (1:DNA) else if (r.val+0)%P=L then 2 else 0)≠0
      simp [hz]
    · by_cases hle : r.val≤L
      · refine ⟨⟨L-r.val,by omega⟩,?_⟩
        change (if (r.val+(L-r.val))%P=0 then (1:DNA)
          else if (r.val+(L-r.val))%P=L then 2 else 0)≠0
        rw [show r.val+(L-r.val)=L by omega,Nat.mod_eq_of_lt (by dsimp [P]; omega)]
        simp [show L≠0 by omega]
      · refine ⟨⟨P-r.val,by dsimp [P] at *; omega⟩,?_⟩
        change (if (r.val+(P-r.val))%P=0 then (1:DNA)
          else if (r.val+(P-r.val))%P=L then 2 else 0)≠0
        rw [show r.val+(P-r.val)=P by omega,Nat.mod_self]
        simp
  have hinjmarker (r s : Fin (background L hL).len) (i : Fin (L-1))
      (h : (background L hL).window (L-1) r i=(background L hL).window (L-1) s i)
      (hn : (background L hL).window (L-1) r i≠0) : r=s := by
    change (if (r.val+i.val)%P=0 then (1:DNA) else if (r.val+i.val)%P=L then 2 else 0)=
      (if (s.val+i.val)%P=0 then (1:DNA) else if (s.val+i.val)%P=L then 2 else 0) at h
    change (if (r.val+i.val)%P=0 then (1:DNA) else if (r.val+i.val)%P=L then 2 else 0)≠0 at hn
    apply Fin.ext
    apply hmod r.val s.val i.val r.isLt s.isLt i.isLt
    by_cases hr0 : (r.val+i.val)%P=0 <;>
      by_cases hrL : (r.val+i.val)%P=L <;>
      by_cases hs0 : (s.val+i.val)%P=0 <;>
      by_cases hsL : (s.val+i.val)%P=L <;>
      simp only [hr0,hrL,hs0,hsL,show L≠0 by omega,ite_true,ite_false] at h hn ⊢ <;>
      first | omega | contradiction | exact False.elim (hn rfl) |
        exact False.elim (by revert h; decide)
  intro r s h
  by_cases hr : r.val=1
  · by_cases hs : s.val=1
    · exact Fin.ext (hr.trans hs.symm)
    · obtain ⟨i,hi⟩ := hmarker s hs
      exact (hinjmarker s r i (congrFun h i).symm hi).symm
  · obtain ⟨i,hi⟩ := hmarker r hr
    exact hinjmarker r s i (congrFun h i) hi

#print axioms background_prefix_injective

/-- Mixtures with a dominated exceptional component have quadratic
Hellinger loss in their mixing-weight difference. No full support
assumption is needed. -/
theorem dominated_mixture_affinity {W : Type*} [Fintype W]
    (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (hd : ∀ w, q w ≤ 3*p w)
    (a b : ℝ) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b<1) :
    1-(a-b)^2/(1-b) ≤ hellinger
      (fun w => (1-a)*p w+a*q w)
      (fun w => (1-b)*p w+b*q w) := by
  let u : W → ℝ := fun w => (1-a)*p w+a*q w
  let v : W → ℝ := fun w => (1-b)*p w+b*q w
  have hu : IsPmf u := by
    constructor
    · intro w
      dsimp [u]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (hp.1 w)) (mul_nonneg ha.1 (hq.1 w))
    · dsimp [u]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hp.2,hq.2]
      ring
  have hv : IsPmf v := by
    constructor
    · intro w
      dsimp [v]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hb.2.le) (hp.1 w)) (mul_nonneg hb.1 (hq.1 w))
    · dsimp [v]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hp.2,hq.2]
      ring
  have hbpos : 0<1-b := by linarith [hb.2]
  have hpoint (w : W) : (Real.sqrt (u w)-Real.sqrt (v w))^2 ≤
      (a-b)^2/(1-b)*(p w+q w) := by
    by_cases hz : p w=0
    · have hqz : q w=0 := by linarith [hd w,hq.1 w]
      simp [u,v,hz,hqz]
    · have hpw : 0<p w := lt_of_le_of_ne (hp.1 w) (Ne.symm hz)
      have hpoly : (q w-p w)^2 ≤ p w*(p w+q w) := by
        nlinarith [mul_nonneg (hq.1 w) (sub_nonneg.mpr (hd w))]
      have hmul := mul_le_mul_of_nonneg_left hpoly (sq_nonneg (a-b))
      have hdiff : u w-v w=(a-b)*(q w-p w) := by dsimp [u,v]; ring
      have hsq : (Real.sqrt (u w)-Real.sqrt (v w))^2 *
          (Real.sqrt (u w)+Real.sqrt (v w))^2 = (u w-v w)^2 := by
        nlinarith [Real.sq_sqrt (hu.1 w),Real.sq_sqrt (hv.1 w)]
      have hvlo : (1-b)*p w≤v w := by
        dsimp [v]
        linarith [mul_nonneg hb.1 (hq.1 w)]
      have hvsq : v w≤(Real.sqrt (u w)+Real.sqrt (v w))^2 := by
        nlinarith [Real.sq_sqrt (hv.1 w),sq_nonneg (Real.sqrt (u w)),
          mul_nonneg (Real.sqrt_nonneg (u w)) (Real.sqrt_nonneg (v w))]
      have hchain := mul_le_mul_of_nonneg_left (hvlo.trans hvsq)
        (sq_nonneg (Real.sqrt (u w)-Real.sqrt (v w)))
      rw [hsq,hdiff,mul_pow] at hchain
      have hres := hchain.trans hmul
      have hc : (Real.sqrt (u w)-Real.sqrt (v w))^2*(1-b) ≤
          (a-b)^2*(p w+q w) := by
        apply le_of_mul_le_mul_right _ hpw
        convert hres using 1 <;> ring
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hbpos).mpr hc
  have hsum := Finset.sum_le_sum (fun w (_ : w∈Finset.univ) => hpoint w)
  rw [hellinger_sq_identity u v hu.1 hv.1 hu.2 hv.2,← Finset.mul_sum,
    Finset.sum_add_distrib,hp.2,hq.2] at hsum
  change _ ≤ hellinger u v
  linarith

/-- The short background and exceptional read yield a binary testing
lower bound for every pair of mixing weights. This is a statement about
the two explicit noisy mixture laws, before their genome realization. -/
theorem exclusion_mixture_binary_risk (L : ℕ) (hL : 2≤L)
    (a b : ℝ) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b<1)
    (hsmall : 0≤1-(a-b)^2/(1-b)) (n : ℕ)
    (f : (Fin n → DNARead L) → ℝ) (hf : ∀ t, 0≤f t ∧ f t≤1) :
    (1-(a-b)^2/(1-b))^(2*n)/4 ≤
    max
      (∑ t, tupleLikelihood
        (fun w => (1-a)*noisyLaw 1 (background L hL) L w +
          a*readChannel 1 (fun _ : Fin L => (0:DNA)) w) n t*(1-f t))
      (∑ t, tupleLikelihood
        (fun w => (1-b)*noisyLaw 1 (background L hL) L w +
          b*readChannel 1 (fun _ : Fin L => (0:DNA)) w) n t*f t) := by
  let p := noisyLaw 1 (background L hL) L
  let q := readChannel 1 (fun _ : Fin L => (0:DNA))
  have hp : IsPmf p := noisyLaw_isPmf 1 (by norm_num) (by norm_num) _ _
  have hq : IsPmf q := by
    constructor
    · intro w
      exact Finset.prod_nonneg fun i _ => baseChannel_nonneg 1 (by norm_num) (by norm_num) _ _
    · exact readChannel_sum 1 _
  have hm (x : ℝ) (hx : 0≤x ∧ x≤1) :
      IsPmf (fun w => (1-x)*p w+x*q w) := by
    constructor
    · intro w
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (hp.1 w)) (mul_nonneg hx.1 (hq.1 w))
    · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hp.2,hq.2]
      ring
  have h := dominated_mixture_affinity p q hp hq (loop_dominated L hL) a b ha hb
  have hr := AssemblyMinimax.iid_binary_risk _ _ (hm a ha) (hm b ⟨hb.1,hb.2.le⟩) n f hf
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hsmall h _) (by norm_num)).trans hr

#print axioms exclusion_mixture_binary_risk
#print axioms dominated_mixture_affinity

#print axioms background_mass_lower
#print axioms loop_dominated
end AssemblyP1.JointExclusionBackground
