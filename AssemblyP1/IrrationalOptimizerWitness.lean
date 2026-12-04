import AssemblyP1.StrictFlowCertificate
import Mathlib.NumberTheory.Real.Irrational

namespace AssemblyP1.IrrationalOptimizerWitness
open SourceFaithfulIs ExactReadLikelihood OrientedRigidity
open RationalBalancedDensity UnrestrictedFlowSupremum StrictFlowCertificate
open scoped BigOperators
abbrev Word := Fin 3 → Fin 4
abbrev Vertex := Fin 2 → Fin 4
def aaa : Word := ![0,0,0]
def aac : Word := ![0,0,1]
def aca : Word := ![0,1,0]
def caa : Word := ![1,0,0]
def cac : Word := ![1,0,1]
def aa : Vertex := ![0,0]
def ac : Vertex := ![0,1]
def ca : Vertex := ![1,0]
def reads : Fin 7 → Word := ![aaa,aac,aac,aca,aca,caa,cac]

noncomputable def z : ℝ := Real.sqrt 73
noncomputable def a : ℝ := 1/7
noncomputable def b : ℝ := (17-z)/42
noncomputable def c : ℝ := (z-5)/28
noncomputable def d : ℝ := (19+z)/84
theorem zsq : z^2=73 := Real.sq_sqrt (by norm_num)
theorem zlo : 8<z := by
  have hz := Real.sqrt_nonneg (73:ℝ)
  change 0≤z at hz
  nlinarith [zsq]
theorem zhi : z<43/5 := by
  have hz := Real.sqrt_nonneg (73:ℝ)
  change 0≤z at hz
  nlinarith [zsq]
theorem bpos : 0<b := by unfold b; linarith [zhi]
theorem cpos : 0<c := by unfold c; linarith [zlo]
theorem dpos : 0<d := by unfold d; linarith [zlo]
noncomputable def delta (w e : Word) (r : ℝ) : ℝ := if e=w then r else 0
noncomputable def star (e : Word) : ℝ :=
  delta aaa e a + delta aac e b + delta aca e d + delta caa e b + delta cac e c
noncomputable def φ (v : Vertex) : ℝ :=
  if v=ac then 7-2/b else if v=ca then 1/b-7 else 0

theorem star_sum (f : Word → ℝ) :
    (∑ e, star e*f e)=a*f aaa+b*f aac+d*f aca+b*f caa+c*f cac := by
  classical
  unfold star delta
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
  simp

theorem prefix_aaa : winPrefix aaa=aa := by decide
theorem suffix_aaa : winSuffix aaa=aa := by decide
theorem prefix_aac : winPrefix aac=aa := by decide
theorem suffix_aac : winSuffix aac=ac := by decide
theorem prefix_aca : winPrefix aca=ac := by decide
theorem suffix_aca : winSuffix aca=ca := by decide
theorem prefix_caa : winPrefix caa=ca := by decide
theorem suffix_caa : winSuffix caa=aa := by decide
theorem prefix_cac : winPrefix cac=ca := by decide
theorem suffix_cac : winSuffix cac=ac := by decide

theorem star_balanced : RealBalancedLaw 3 star := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro e
    unfold star delta
    have ha : 0≤a := by norm_num [a]
    have hb := bpos.le
    have hc := cpos.le
    have hd := dpos.le
    split_ifs <;> positivity
  · have h := star_sum (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    unfold a b c d
    ring
  · intro v
    apply sub_eq_zero.mp
    rw [← divergence_eq]
    unfold divergence
    rw [star_sum,prefix_aaa,suffix_aaa,prefix_aac,suffix_aac,prefix_aca,suffix_aca,
      prefix_caa,suffix_caa,prefix_cac,suffix_cac]
    unfold a b c d
    ring

theorem star_aaa : star aaa=a := by
  have h1 : aaa≠aac := by decide
  have h2 : aaa≠aca := by decide
  have h3 : aaa≠caa := by decide
  have h4 : aaa≠cac := by decide
  simp [star,delta,h1,h2,h3,h4]
theorem star_aac : star aac=b := by
  have h1 : aac≠aaa := by decide
  have h2 : aac≠aca := by decide
  have h3 : aac≠caa := by decide
  have h4 : aac≠cac := by decide
  simp [star,delta,h1,h2,h3,h4]
theorem star_aca : star aca=d := by
  have h1 : aca≠aaa := by decide
  have h2 : aca≠aac := by decide
  have h3 : aca≠caa := by decide
  have h4 : aca≠cac := by decide
  simp [star,delta,h1,h2,h3,h4]
theorem star_caa : star caa=b := by
  have h1 : caa≠aaa := by decide
  have h2 : caa≠aac := by decide
  have h3 : caa≠aca := by decide
  have h4 : caa≠cac := by decide
  simp [star,delta,h1,h2,h3,h4]
theorem star_cac : star cac=c := by
  have h1 : cac≠aaa := by decide
  have h2 : cac≠aac := by decide
  have h3 : cac≠aca := by decide
  have h4 : cac≠caa := by decide
  simp [star,delta,h1,h2,h3,h4]

theorem count_aaa : observedCount reads aaa=1 := by decide
theorem count_aac : observedCount reads aac=2 := by decide
theorem count_aca : observedCount reads aca=2 := by decide
theorem count_caa : observedCount reads caa=1 := by decide
theorem count_cac : observedCount reads cac=1 := by decide
theorem count_other (e : Word) (h1 : e≠aaa) (h2 : e≠aac)
    (h3 : e≠aca) (h4 : e≠caa) (h5 : e≠cac) : observedCount reads e=0 := by
  unfold observedCount
  apply Finset.sum_eq_zero
  intro i _
  fin_cases i <;> simp [reads,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5]

theorem observed_positive : ∀ i,0<star (reads i) := by
  intro i
  fin_cases i <;> simp [reads,star_aaa,star_aac,star_aca,star_caa,star_cac,a,bpos,cpos,dpos]
theorem zero_unobserved (e : Word) (h : observedCount reads e=0) : star e=0 := by
  by_cases h1 : e=aaa
  · subst e; simp [count_aaa] at h
  by_cases h2 : e=aac
  · subst e; simp [count_aac] at h
  by_cases h3 : e=aca
  · subst e; simp [count_aca] at h
  by_cases h4 : e=caa
  · subst e; simp [count_caa] at h
  by_cases h5 : e=cac
  · subst e; simp [count_cac] at h
  simp [star,delta,h1,h2,h3,h4,h5]

theorem phi_aa : φ aa=0 := by
  have h1 : aa≠ac := by decide
  have h2 : aa≠ca := by decide
  simp [φ,h1,h2]
theorem phi_ac : φ ac=7-2/b := by simp [φ]
theorem phi_ca : φ ca=1/b-7 := by
  have h : ca≠ac := by decide
  simp [φ,h]
theorem phi_bounds (v : Vertex) : -3<φ v ∧ φ v≤0 := by
  have hb1 : 1/5 < b := by unfold b; linarith [zhi]
  have hb2 : b < 3/14 := by unfold b; linarith [zlo]
  have hbp := bpos
  unfold φ
  split_ifs
  · constructor
    · have hh : 2/b < 10 := (div_lt_iff₀ hbp).mpr (by linarith)
      linarith
    · have hh : 7 ≤ 2/b := (le_div_iff₀ hbp).mpr (by linarith)
      linarith
  · constructor
    · have hh : 4 < 1/b := (lt_div_iff₀ hbp).mpr (by linarith)
      linarith
    · have hh : 1/b ≤ 7 := (div_le_iff₀ hbp).mpr (by linarith)
      linarith
  · norm_num

theorem certificate (e : Word) : (observedCount reads e:ℝ)/star e ≤
      7-(φ (winSuffix e)-φ (winPrefix e)) := by
  by_cases h1 : e=aaa
  · subst e; rw [count_aaa,star_aaa,prefix_aaa,suffix_aaa,phi_aa]; norm_num [a]
  by_cases h2 : e=aac
  · subst e; rw [count_aac,star_aac,prefix_aac,suffix_aac,phi_aa,phi_ac]; push_cast; linarith
  by_cases h3 : e=aca
  · subst e; rw [count_aca,star_aca,prefix_aca,suffix_aca,phi_ac,phi_ca]
    push_cast
    have hb := bpos.ne'
    have hd := dpos.ne'
    apply le_of_eq
    field_simp
    unfold b d
    nlinarith [zsq]
  by_cases h4 : e=caa
  · subst e; rw [count_caa,star_caa,prefix_caa,suffix_caa,phi_aa,phi_ca]; push_cast; linarith
  by_cases h5 : e=cac
  · subst e; rw [count_cac,star_cac,prefix_cac,suffix_cac,phi_ca,phi_ac]
    push_cast
    have hb := bpos.ne'
    have hc := cpos.ne'
    apply le_of_eq
    field_simp
    unfold b c
    nlinarith [zsq]
  rw [count_other e h1 h2 h3 h4 h5]
  simp only [Nat.cast_zero,zero_div]
  linarith [(phi_bounds (winSuffix e)).2,(phi_bounds (winPrefix e)).1]

theorem star_unique : ∀ q, RealBalancedLaw 3 q →
    sampleProduct 3 7 reads q ≤ sampleProduct 3 7 reads star ∧
    (sampleProduct 3 7 reads q = sampleProduct 3 7 reads star → q=star) := by
  apply unique_max_of_certificate 3 7 reads star star_balanced observed_positive zero_unobserved φ
  exact certificate

theorem b_irrational : Irrational b := by
  have hz : Irrational z := by
    unfold z
    exact Nat.Prime.irrational_sqrt (show Nat.Prime 73 by decide)
  rintro ⟨q,hq⟩
  apply hz
  refine ⟨17-42*q,?_⟩
  push_cast
  unfold b at hq
  linarith

/-- The printed optimal law is irrational on an observed edge, so
no finite circular genome of any positive length can attain the maximum. -/
theorem no_iid_max :
    ¬ ∃ G : Genome (Fin 4), ∀ D : Genome (Fin 4),
      iidLikelihood D 3 7 reads ≤ iidLikelihood G 3 7 reads := by
  rintro ⟨G,hG⟩
  let p : Word → ℝ := fun e => (readMass G 3 e:ℝ)
  have hp := realBalanced_cast 3 (readMass G 3) (UnrestrictedRationalFlowMax.readMass_balancedLaw G 3)
  have hprod : sampleProduct 3 7 reads p = (iidLikelihood G 3 7 reads:ℝ) := by
    unfold sampleProduct iidLikelihood p
    simp only [Rat.cast_prod]
  have hl := bound_extends_to_real G 3 7 (by decide) reads
    (iidLikelihood G 3 7 reads:ℝ) (fun D => by exact_mod_cast hG D) star star_balanced
  rw [← hprod] at hl
  have hu := star_unique p hp
  have heq := hu.2 (le_antisymm hu.1 hl)
  have hh := congrFun heq aac
  change (readMass G 3 aac:ℝ)=star aac at hh
  rw [star_aac] at hh
  exact b_irrational ⟨readMass G 3 aac,hh⟩

theorem no_multinomial_max :
    ¬ ∃ G : Genome (Fin 4), ∀ D : Genome (Fin 4),
      exactMultinomialLikelihood D 3 7 reads ≤ exactMultinomialLikelihood G 3 7 reads := by
  rintro ⟨G,hG⟩
  exact no_iid_max ⟨G,fun D => le_of_mul_le_mul_left (hG D) (multinomialFactor_pos 3 7 reads)⟩

def truth : Genome (Fin 4) := ⟨6,by decide,![0,0,0,1,0,1]⟩
def starts : Fin 7 → Fin 6 := ![0,1,1,2,4,5,3]
theorem reads_realized : ∀ i, reads i=truth.window 3 (starts i) := by decide
theorem truth_likelihood_positive : 0 < iidLikelihood truth 3 7 reads := by
  unfold iidLikelihood
  apply Finset.prod_pos
  intro i _
  unfold readMass readCount
  apply div_pos
  · apply Nat.cast_pos.mpr
    apply Finset.card_pos.mpr
    exact ⟨starts i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(reads_realized i).symm⟩⟩
  · exact_mod_cast truth.len_pos

theorem truth_primitive : AssemblyP1.PopulationReduction.IsPrimitive truth.sym := by
  rintro ⟨H,hH,U,q,hq,hG,heq⟩
  change H*q=6 at hG
  have hle : H*2≤6 := by
    rw [← hG]
    exact Nat.mul_le_mul_left H (by omega)
  have hperiod (i j : Fin 6) (h : i.val%H=j.val%H) : truth.sym i=truth.sym j := by
    rw [heq i,heq j]
    congr 1
    exact Fin.ext h
  have hc : H=1 ∨ H=2 ∨ H=3 := by omega
  rcases hc with rfl|rfl|rfl
  · have h := hperiod 0 3 (by decide)
    change (0:Fin 4)=1 at h
    contradiction
  · have h := hperiod 1 3 (by decide)
    change (0:Fin 4)=1 at h
    contradiction
  · have h := hperiod 0 3 (by decide)
    change (0:Fin 4)=1 at h
    contradiction

/-- The same sample from AAACAC as in the paper has finite positive
supremum, with the explicit unique irrational optimal law. -/
theorem irrational_nonattainment :
    AssemblyP1.PopulationReduction.IsPrimitive truth.sym ∧
    (∀ i,reads i=truth.window 3 (starts i)) ∧
    0 < iidLikelihood truth 3 7 reads ∧ RealBalancedLaw 3 star ∧
    (∀ q, RealBalancedLaw 3 q →
      sampleProduct 3 7 reads q ≤ sampleProduct 3 7 reads star ∧
      (sampleProduct 3 7 reads q = sampleProduct 3 7 reads star → q=star)) ∧
    Irrational (star aac) ∧
    IsLUB (Set.range (fun D : Genome (Fin 4) => (exactMultinomialLikelihood D 3 7 reads:ℝ)))
      ((multinomialFactor 3 7 reads:ℝ)*sampleProduct 3 7 reads star) ∧
    ¬ ∃ G : Genome (Fin 4), ∀ D : Genome (Fin 4),
      exactMultinomialLikelihood D 3 7 reads ≤ exactMultinomialLikelihood G 3 7 reads := by
  refine ⟨truth_primitive,reads_realized,truth_likelihood_positive,star_balanced,star_unique,?_,?_,no_multinomial_max⟩
  · rw [star_aac]
    exact b_irrational
  · obtain ⟨p,hp,hm,_,hsup⟩ := unrestricted_multinomial_supremum truth 3 7 (by decide) reads
    have heq := (star_unique p hp).2 (le_antisymm (star_unique p hp).1 (hm star star_balanced))
    rwa [heq] at hsup

#print axioms irrational_nonattainment
#print axioms star_unique
end AssemblyP1.IrrationalOptimizerWitness
