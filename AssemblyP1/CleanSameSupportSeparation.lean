import AssemblyP1.CleanCountComparison
import AssemblyP1.CleanAllLengthsStructure

/-! A shorter same-support separation proof: no periodic extension argument
is necessary. Primitive window growth gives |support|≥L+1 and the changed
types are at most the total count increment. -/
namespace AssemblyP1.CleanSameSupportSeparation
open Finset FiniteReadRecovery CleanCountComparison CleanAllLengthsStructure
open scoped Classical BigOperators
variable {W : Type*} [Fintype W] [DecidableEq W]

def changed (a b : W → ℕ) : Finset W :=
  Finset.univ.filter (fun w => a w ≠ b w)

/-- Partition into changed and unchanged types; total increment exactly Δ. -/
theorem changed_sum (a b : W → ℕ) (g h : ℕ)
    (ha : ∑ w, a w=g) (hb : ∑ w, b w=h) :
    (∑ w ∈ changed a b, b w) = (∑ w ∈ changed a b, a w)+(h-g) ∧
      (∑ w ∈ (changed a b)ᶜ, a w)= (∑ w ∈ (changed a b)ᶜ, b w)
      ∨ h<g := by
  by_cases hgh : g≤h
  · left
    have heq : (∑ w ∈ (changed a b)ᶜ, a w)= (∑ w ∈ (changed a b)ᶜ, b w) := by
      apply Finset.sum_congr rfl
      intro w hw
      simpa [changed] using hw
    have hsa := Finset.sum_compl_add_sum (changed a b) a
    have hsb := Finset.sum_compl_add_sum (changed a b) b
    rw [ha] at hsa
    rw [hb,←heq] at hsb
    exact ⟨by omega,heq⟩
  · exact Or.inr (by omega)

theorem changed_card_le (a b : W → ℕ) (g h : ℕ)
    (ha : ∑ w, a w=g) (hb : ∑ w, b w=h)
    (hmono : ∀ w, a w≤b w) : (changed a b).card≤h-g := by
  have hs := changed_sum a b g h ha hb
  have hgh : g≤h := by rw [←ha,←hb]; exact Finset.sum_le_sum (fun w _ => hmono w)
  obtain ⟨hs,_⟩ := hs.resolve_right (by omega)
  have hi : ∑ w ∈ changed a b, (a w+1) ≤ ∑ w ∈ changed a b, b w := by
    apply Finset.sum_le_sum
    intro w hw
    have hne : a w≠b w := (Finset.mem_filter.mp hw).2
    have hm := hmono w
    omega
  rw [Finset.sum_add_distrib] at hi
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at hi
  omega

/-- The mass of unchanged types is at least their number, so the
unchanged mass is at least support cardinality minus Δ. -/
theorem unchanged_mass_card (a b : W → ℕ) (g h : ℕ)
    (ha : ∑ w, a w=g) (hb : ∑ w, b w=h) (hmono : ∀ w,a w≤b w) :
    (positiveSupport a).card ≤
      (∑ w ∈ (changed a b)ᶜ, a w)+(h-g) := by
  classical
  let K := changed a b
  have hcard := changed_card_le a b g h ha hb hmono
  let U := (positiveSupport a).filter (fun w => w∉K)
  let V := (positiveSupport a).filter (fun w => w∈K)
  have hparts : U.card+V.card=(positiveSupport a).card := by
    dsimp [U,V]
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (fun w => w∈K)
  have hv : V.card≤K.card := by
    apply Finset.card_le_card
    intro w hw
    exact (Finset.mem_filter.mp hw).2
  have hu : U.card≤∑ w ∈ Kᶜ,a w := by
    calc
      _ ≤ ∑ w ∈ U,a w := by
        rw [show U.card = ∑ _w ∈ U,(1:ℕ) by simp]
        apply Finset.sum_le_sum
        intro w hw
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun w hw => Finset.mem_compl.mpr (Finset.mem_filter.mp hw).2)
        (fun _ _ _ => Nat.zero_le _)
  change K.card≤h-g at hcard
  change (positiveSupport a).card ≤ (∑ w ∈ Kᶜ,a w)+(h-g)
  omega

omit [DecidableEq W] in
/-- Changed mass is bounded by the heavy mass of the true spectrum,
whether the truth is the shorter or longer law. -/
theorem changed_mass_le (a b : W → ℕ) (r : ℕ)
    (hmono : ∀ w,a w≤b w)
    (hheavy : ∀ w,a w≠b w → 2≤a w ∧ 2≤b w)
    (hexcess : (∑ w ∈ positiveSupport a, (a w-1)) ≤ r ∨
        (∑ w ∈ positiveSupport b, (b w-1)) ≤ r) :
    ∑ w ∈ changed a b,a w ≤ 2*r := by
  classical
  have hsuba : changed a b ⊆ (positiveSupport a).filter (fun w => 2≤a w) := by
    intro w hw
    have h := (hheavy w (Finset.mem_filter.mp hw).2).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,h⟩
  have hsubb : changed a b ⊆ (positiveSupport b).filter (fun w => 2≤b w) := by
    intro w hw
    have h := (hheavy w (Finset.mem_filter.mp hw).2).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,h⟩
  rcases hexcess with ha|hb
  · have h := Finset.sum_le_sum_of_subset_of_nonneg hsuba (fun w _ _ => Nat.zero_le (a w))
    exact h.trans ((heavy_mass_le_excess a).trans (by omega))
  · have hm : ∑ w ∈ changed a b,a w≤∑ w ∈ changed a b,b w :=
      Finset.sum_le_sum (fun w _ => hmono w)
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsubb (fun w _ _ => Nat.zero_le (b w))
    exact hm.trans (h.trans ((heavy_mass_le_excess b).trans (by omega)))

/-- A common unit count guarantees positive unchanged mass. -/
theorem unchanged_mass_pos (a b : W → ℕ) (w : W)
    (ha : a w=1) (hb : b w=1) : 1≤∑ v ∈ (changed a b)ᶜ,a v := by
  have hw : w∈(changed a b)ᶜ := by simp [changed,ha,hb]
  have h := Finset.single_le_sum (f:=a) (fun v _ => Nat.zero_le _) hw
  simpa [ha] using h

/-- For normalized count laws, grouped unchanged mass gives a lower
bound M Δ²/(8 h³) by a rationalized square-root difference. -/
theorem unchanged_affinity_gap (a b : W → ℕ) (g h : ℝ)
    (hg : 0<g) (hgh : g<h)
    (hp : IsPmf (fun w => (a w:ℝ)/g)) (hq : IsPmf (fun w => (b w:ℝ)/h)) :
    ((∑ w ∈ (changed a b)ᶜ,a w):ℝ)*(h-g)^2/(8*h^3)
      ≤ 1-hellinger (fun w => (a w:ℝ)/g) (fun w => (b w:ℝ)/h) := by
  classical
  let U := (changed a b)ᶜ
  let M : ℝ := (∑ w ∈ U,a w:ℕ)
  have hM : 0≤M := by dsimp [M]; positivity
  have hh : 0<h := hg.trans hgh
  have heq : ∑ w ∈ U,a w=∑ w ∈ U,b w := by
    apply Finset.sum_congr rfl
    intro w hw
    simpa [U,changed] using hw
  have hpU : ∑ w ∈ U,(a w:ℝ)/g=M/g := by
    rw [←Finset.sum_div]; dsimp [M]; push_cast; rfl
  have hqU : ∑ w ∈ U,(b w:ℝ)/h=M/h := by
    rw [←Finset.sum_div]; dsimp [M]; rw [heq]; push_cast; rfl
  have hgrp := grouped_hellinger_lower (fun w => (a w:ℝ)/g)
    (fun w => (b w:ℝ)/h) hp hq U
  rw [hpU,hqU] at hgrp
  have hrootg := Real.sq_sqrt hg.le
  have hrooth := Real.sq_sqrt hh.le
  have hsg : 0<Real.sqrt g := Real.sqrt_pos.2 hg
  have hsh : 0<Real.sqrt h := Real.sqrt_pos.2 hh
  have hsle : Real.sqrt g≤Real.sqrt h := Real.sqrt_le_sqrt hgh.le
  have hdiff : (h-g)/(2*h*Real.sqrt h) ≤ 1/Real.sqrt g-1/Real.sqrt h := by
    have hnum : h-g=(Real.sqrt h-Real.sqrt g)*(Real.sqrt h+Real.sqrt g) := by nlinarith
    have hden : Real.sqrt g*Real.sqrt h*(Real.sqrt h+Real.sqrt g) ≤ 2*h*Real.sqrt h := by
      calc
        _ ≤ Real.sqrt h*Real.sqrt h*(2*Real.sqrt h) := by gcongr; linarith
        _ = _ := by rw [←sq, hrooth]; ring
    have hdenpos : 0<Real.sqrt g*Real.sqrt h*(Real.sqrt h+Real.sqrt g) := by positivity
    have hs := div_le_div_of_nonneg_left (sub_nonneg.mpr hgh.le) hdenpos hden
    have he : (h-g)/(Real.sqrt g*Real.sqrt h*(Real.sqrt h+Real.sqrt g)) =
        1/Real.sqrt g-1/Real.sqrt h := by
      rw [hnum]
      field_simp
    rwa [he] at hs
  have hpos : 0≤(h-g)/(2*h*Real.sqrt h) := by positivity
  have hsq := pow_le_pow_left₀ hpos hdiff 2
  have hsq' : (h-g)^2/(4*h^3) ≤ (1/Real.sqrt g-1/Real.sqrt h)^2 := by
    convert hsq using 1
    rw [div_pow]
    congr 1
    calc (4*h^3) = 4*h^2*h := by ring
      _ = 4*h^2*(Real.sqrt h)^2 := by rw [hrooth]
      _ = (2*h*Real.sqrt h)^2 := by ring
  rw [Real.sqrt_div hM,Real.sqrt_div hM] at hgrp
  have he : (1/2:ℝ)*(Real.sqrt M/Real.sqrt h-Real.sqrt M/Real.sqrt g)^2 =
      (M/2)*(1/Real.sqrt g-1/Real.sqrt h)^2 := by
    have hM2 := Real.sq_sqrt hM
    rw [show Real.sqrt M/Real.sqrt h-Real.sqrt M/Real.sqrt g =
      -(Real.sqrt M)*(1/Real.sqrt g-1/Real.sqrt h) by ring,
      mul_pow,neg_sq,hM2]
    ring
  rw [he] at hgrp
  have hmul := mul_le_mul_of_nonneg_left hsq' (show 0≤M/2 by positivity)
  have hform : M*(h-g)^2/(8*h^3) = (M/2)*((h-g)^2/(4*h^3)) := by ring
  rw [← Nat.cast_sum]
  change M*(h-g)^2/(8*h^3) ≤ _
  rw [hform]
  exact hmul.trans hgrp

/-- Large-excess regime: unchanged support cardinality alone pays the
desired affinity gap, avoiding any periodic continuation argument. -/
theorem large_excess_separation (a b : W → ℕ) (G g h L : ℕ)
    (hL : 2≤L) (hLG : L<G) (hlarge : G≤4*(G-L))
    (hgl : 0<g) (hgh : g<h) (hhhi : (h:ℝ)≤(1.12:ℝ)*G)
    (ha : ∑ w,a w=g) (hb : ∑ w,b w=h)
    (hmono : ∀ w,a w≤b w) (hcard : L+1≤(positiveSupport a).card)
    (hunit : ∃ w, a w=1 ∧ b w=1)
    (hp : IsPmf (fun w => (a w:ℝ)/g)) (hq : IsPmf (fun w => (b w:ℝ)/h)) :
    (1/500:ℝ)*((h-g:ℕ):ℝ)/((G:ℝ)^2*((G-L:ℕ):ℝ)/L)
      ≤ 1-hellinger (fun w => (a w:ℝ)/g) (fun w => (b w:ℝ)/h) := by
  classical
  let Δ : ℕ := h-g
  let M : ℕ := ∑ w ∈ (changed a b)ᶜ,a w
  let r : ℕ := G-L
  have hΔ : 1≤Δ := by dsimp [Δ]; omega
  obtain ⟨w,hw,hw'⟩ := hunit
  have hM : 1≤M := unchanged_mass_pos a b w hw hw'
  have hML : L+1≤M+Δ := hcard.trans (unchanged_mass_card a b g h ha hb hmono)
  have hMD : L≤2*M*Δ := by
    by_cases hc : L≤2*Δ
    · calc L ≤ 2*Δ := hc
           _ ≤ 2*M*Δ := by
             have ht := Nat.mul_le_mul_right (2*Δ) hM
             nlinarith
    · have hm : L≤2*M := by omega
      calc L ≤ 2*M := hm
           _ ≤ 2*M*Δ := by
             simpa only [mul_one] using Nat.mul_le_mul_left (2*M) hΔ
  have hG : (0:ℝ)<G := by exact_mod_cast (show 0<G by omega)
  have hgr : (0:ℝ)<g := by exact_mod_cast hgl
  have hhr : (g:ℝ)<h := by exact_mod_cast hgh
  have hLr : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have hrr : (0:ℝ)<r := by exact_mod_cast (show 0<r by dsimp [r]; omega)
  have hDr : (0:ℝ)<Δ := by exact_mod_cast (show 0<Δ by omega)
  have hMr : (0:ℝ)≤M := by positivity
  have hMDreal : (L:ℝ)≤2*(M:ℝ)*(Δ:ℝ) := by exact_mod_cast hMD
  have hMDD : (L:ℝ)*(Δ:ℝ)≤2*(M:ℝ)*(Δ:ℝ)^2 := by
    have ht := mul_le_mul_of_nonneg_right hMDreal hDr.le
    nlinarith
  have hH := unchanged_affinity_gap a b (g:ℝ) (h:ℝ) hgr hhr hp hq
  have hcast : (h:ℝ)-(g:ℝ)=(Δ:ℝ) := by dsimp [Δ]; rw [Nat.cast_sub hgh.le]
  rw [←Nat.cast_sum,hcast] at hH
  change (M:ℝ)*(Δ:ℝ)^2/(8*(h:ℝ)^3) ≤ _ at hH
  have h1 : (L:ℝ)*(Δ:ℝ)/(16*(h:ℝ)^3)≤(M:ℝ)*(Δ:ℝ)^2/(8*(h:ℝ)^3) := by
    rw [show (16:ℝ)*(h:ℝ)^3=2*(8*(h:ℝ)^3) by ring]
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hcube : (h:ℝ)^3≤2*(G:ℝ)^3 := by
    calc _ ≤ ((1.12:ℝ)*G)^3 := pow_le_pow_left₀ (by positivity) hhhi 3
         _ ≤ _ := by rw [mul_pow]; norm_num; nlinarith [show 0≤(G:ℝ)^3 by positivity]
  have hhpos : (0:ℝ)<h := hgr.trans hhr
  have h2 : (L:ℝ)*(Δ:ℝ)/(32*(G:ℝ)^3)≤(L:ℝ)*(Δ:ℝ)/(16*(h:ℝ)^3) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  have hlargeR : (G:ℝ)≤4*(r:ℝ) := by exact_mod_cast hlarge
  have h3 : (1/500:ℝ)*(Δ:ℝ)/((G:ℝ)^2*(r:ℝ)/L)
       ≤ (L:ℝ)*(Δ:ℝ)/(32*(G:ℝ)^3) := by
    rw [div_div_eq_mul_div]
    rw [show (1/500:ℝ)*(Δ:ℝ)*L/((G:ℝ)^2*r)=
      ((L:ℝ)*(Δ:ℝ))/(500*(G:ℝ)^2*r) by ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have ht := mul_le_mul_of_nonneg_left hlargeR (show 0≤(32:ℝ)*(G:ℝ)^2 by positivity)
    have hpos : 0≤(G:ℝ)^2*(r:ℝ) := by positivity
    nlinarith
  exact h3.trans (h2.trans (h1.trans hH))

/-- Near-full regime: the changed group has small total heavy mass.
The truth is one of the two laws, not an independent third spectrum. -/
theorem small_excess_separation (a b : W → ℕ) (G g h L : ℕ)
    (hL : 2≤L) (hLG : L<G) (hsmall : 4*(G-L)≤G)
    (hglo : (0.89:ℝ)*G≤g) (hgh : g<h) (hhhi : (h:ℝ)≤(1.12:ℝ)*G)
    (ha : ∑ w,a w=g) (hb : ∑ w,b w=h)
    (hmono : ∀ w,a w≤b w)
    (hheavy : ∀ w,a w≠b w → 2≤a w ∧ 2≤b w)
    (htruth : (G=g ∧ (∑ w ∈ positiveSupport a, (a w-1))≤G-L) ∨
        (G=h ∧ (∑ w ∈ positiveSupport b, (b w-1))≤G-L))
    (hp : IsPmf (fun w => (a w:ℝ)/g)) (hq : IsPmf (fun w => (b w:ℝ)/h)) :
    (1/500:ℝ)*((h-g:ℕ):ℝ)/((G:ℝ)^2*((G-L:ℕ):ℝ)/L)
      ≤ 1-hellinger (fun w => (a w:ℝ)/g) (fun w => (b w:ℝ)/h) := by
  classical
  let K := changed a b
  let A : ℕ := ∑ w ∈ K,a w
  let B : ℕ := ∑ w ∈ K,b w
  let M : ℕ := ∑ w ∈ Kᶜ,a w
  let Δ : ℕ := h-g
  let r : ℕ := G-L
  have hΔ : 1≤Δ := by dsimp [Δ]; omega
  have hr : 1≤r := by dsimp [r]; omega
  have hG : (0:ℝ)<G := by exact_mod_cast (show 0<G by omega)
  have hg : (0:ℝ)<g := lt_of_lt_of_le (by positivity) hglo
  have hghR : (g:ℝ)<h := by exact_mod_cast hgh
  have hh : (0:ℝ)<h := hg.trans hghR
  have hD : (0:ℝ)<Δ := by exact_mod_cast (show 0<Δ by omega)
  have hBA : B=A+Δ := ((changed_sum a b g h ha hb).resolve_right (by omega)).1
  have hMA : M+A=g := by
    dsimp [M,A,K]
    rw [Finset.sum_compl_add_sum,ha]
  have hexc : (∑ w ∈ positiveSupport a, (a w-1))≤r ∨
      (∑ w ∈ positiveSupport b, (b w-1))≤r := by
    rcases htruth with h|h
    · exact Or.inl h.2
    · exact Or.inr h.2
  have hA : A≤2*r := changed_mass_le a b r hmono hheavy hexc
  have hMR : (M:ℝ)+(A:ℝ)=g := by exact_mod_cast hMA
  have hAR : (A:ℝ)≤2*(r:ℝ) := by exact_mod_cast hA
  have hsmallR : 4*(r:ℝ)≤G := by exact_mod_cast hsmall
  have hM : (0.39:ℝ)*G≤M := by linarith
  have hMpos : 0<(M:ℝ) := lt_of_lt_of_le (by positivity) hM
  have hBAR : (B:ℝ)=(A:ℝ)+(Δ:ℝ) := by exact_mod_cast hBA
  have hdiff : (h:ℝ)=(g:ℝ)+(Δ:ℝ) := by
    have hnat : h=g+Δ := by dsimp [Δ];omega
    exact_mod_cast hnat
  have hpK : (∑ w ∈ K,(a w:ℝ)/g)=(A:ℝ)/g := by
    rw [←Finset.sum_div]; dsimp [A]; push_cast; rfl
  have hqK : (∑ w ∈ K,(b w:ℝ)/h)=(B:ℝ)/h := by
    rw [←Finset.sum_div]; dsimp [B]; push_cast; rfl
  have hmassgap : (B:ℝ)/h-(A:ℝ)/g = (Δ:ℝ)*(M:ℝ)/((g:ℝ)*h) := by
    field_simp
    rw [hBAR,hdiff,←hMR]
    ring
  have hsum : (A:ℝ)/g+(B:ℝ)/h≤4*((r:ℝ)+Δ)/(G:ℝ) := by
    rcases htruth with ⟨hGg,_⟩|⟨hGh,hBex⟩
    · have hgg : (G:ℝ)=g := by exact_mod_cast hGg
      have h1 : (A:ℝ)/g≤2*(r:ℝ)/G := by rw [←hgg]; exact div_le_div_of_nonneg_right hAR hG.le
      have h2 : (B:ℝ)/h≤(2*(r:ℝ)+Δ)/G := by
        calc
          _ ≤ (B:ℝ)/G := div_le_div_of_nonneg_left (by positivity) hG (by linarith)
          _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hG.le
      have h3 : 2*(r:ℝ)/G+(2*(r:ℝ)+Δ)/G≤4*((r:ℝ)+Δ)/G := by
        rw [←add_div]
        exact div_le_div_of_nonneg_right (by linarith) hG.le
      linarith
    · have hsub : K ⊆ (positiveSupport b).filter (fun w => 2≤b w) := by
        intro w hw
        have hb := (hheavy w (Finset.mem_filter.mp hw).2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,hb⟩
      have hB : B≤2*r := by
        have he := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => Nat.zero_le (b w))
        exact he.trans ((heavy_mass_le_excess b).trans (by dsimp [r];omega))
      have hBR : (B:ℝ)≤2*(r:ℝ) := by exact_mod_cast hB
      have hGG : (G:ℝ)=h := by exact_mod_cast hGh
      have h1 : (B:ℝ)/h≤2*(r:ℝ)/G := by rw [←hGG];exact div_le_div_of_nonneg_right hBR hG.le
      have h2 : (A:ℝ)/g≤(B:ℝ)/h := by
        have hn : 0≤(Δ:ℝ)*(M:ℝ)/((g:ℝ)*h) := by positivity
        linarith
      have h3 : 2*(2*(r:ℝ)/G)≤4*((r:ℝ)+Δ)/G := by
        rw [show 2*(2*(r:ℝ)/G)=4*(r:ℝ)/G by ring]
        exact div_le_div_of_nonneg_right (by linarith) hG.le
      linarith
  have hgap : (Δ:ℝ)*(M:ℝ)/((g:ℝ)*h)≤|(B:ℝ)/h-(A:ℝ)/g| := by
    rw [←hmassgap];exact le_abs_self _
  have hLr : (2:ℝ)≤L := by exact_mod_cast hL
  have hLG' : (L:ℝ)≤G := by exact_mod_cast hLG.le
  have hghi : (g:ℝ)≤(1.12:ℝ)*G := hghR.le.trans hhhi
  exact same_support_separation_of_group _ _ hp hq K (G:ℝ) (g:ℝ) (h:ℝ) r Δ (L:ℝ)
    hG hLr hLG' hr hΔ hg hh hglo hghi hhhi ((A:ℝ)/g) ((B:ℝ)/h) (M:ℝ)
    hpK.symm hqK.symm hMpos hM hgap hsum

/-- Both regimes with one constant. The assumptions are support
cardinality, a unit true count, and the actual integer-count filter. -/
theorem count_separation (a b : W → ℕ) (G g h L : ℕ)
    (hL : 2≤L) (hLG : L<G) (hgh : g<h)
    (hglo : (0.89:ℝ)*G≤g) (hhhi : (h:ℝ)≤(1.12:ℝ)*G)
    (ha : ∑ w,a w=g) (hb : ∑ w,b w=h)
    (hsupp : ∀ w,0<a w ↔ 0<b w)
    (hclose : ∀ w, |(a w:ℝ)/g-(b w:ℝ)/h|≤(0.061:ℝ)/G)
    (hcard : L+1≤(positiveSupport a).card)
    (htruth : (G=g ∧ (∑ w ∈ positiveSupport a, (a w-1))≤G-L ∧ ∃ w,a w=1) ∨
        (G=h ∧ (∑ w ∈ positiveSupport b, (b w-1))≤G-L ∧ ∃ w,b w=1))
    (hp : IsPmf (fun w => (a w:ℝ)/g)) (hq : IsPmf (fun w => (b w:ℝ)/h)) :
    (1/500:ℝ)*((h-g:ℕ):ℝ)/((G:ℝ)^2*((G-L:ℕ):ℝ)/L)
      ≤ 1-hellinger (fun w => (a w:ℝ)/g) (fun w => (b w:ℝ)/h) := by
  have hG : (0:ℝ)<G := by exact_mod_cast (show 0<G by omega)
  have hgl : (0:ℝ)<g := lt_of_lt_of_le (by positivity) hglo
  have hglN : 0<g := by exact_mod_cast hgl
  have hghR : (g:ℝ)≤h := by exact_mod_cast hgh.le
  obtain ⟨hmono,hheavy⟩ := changed_heavy a b (G:ℝ) (g:ℝ) (h:ℝ)
    hG hglo hghR hhhi hsupp hclose
  have hu : ∃ w,a w=1 ∧ b w=1 := by
    rcases htruth with ⟨_,_,w,hw⟩|⟨_,_,w,hw⟩
    · refine ⟨w,hw,?_⟩
      have hb' := hmono w
      by_contra h
      have hh := hheavy w (by omega)
      omega
    · refine ⟨w,?_,hw⟩
      have ha' := (hsupp w).mpr (by omega)
      have hb' := hmono w
      omega
  by_cases hl : G≤4*(G-L)
  · exact large_excess_separation a b G g h L hL hLG hl hglN hgh hhhi ha hb hmono hcard hu hp hq
  · have ht : (G=g ∧ (∑ w ∈ positiveSupport a, (a w-1))≤G-L) ∨
        (G=h ∧ (∑ w ∈ positiveSupport b, (b w-1))≤G-L) := by
      rcases htruth with h|h
      · exact Or.inl ⟨h.1,h.2.1⟩
      · exact Or.inr ⟨h.1,h.2.1⟩
    exact small_excess_separation a b G g h L hL hLG (by omega)
      hglo hgh hhhi ha hb hmono hheavy ht hp hq

#print axioms count_separation
#print axioms small_excess_separation
#print axioms large_excess_separation
#print axioms changed_card_le
#print axioms unchanged_mass_card
#print axioms changed_mass_le
#print axioms unchanged_mass_pos
#print axioms unchanged_affinity_gap
end AssemblyP1.CleanSameSupportSeparation
