import AssemblyP1.CleanLargeGenerator
import AssemblyP1.CleanLinearRuntime

/-! Statistical adequacy of input-derived work guards. The constants
are generous; optimizing them is not part of the milestone. -/
namespace AssemblyP1.CleanGuardSuccess
open CleanLinearRuntime CleanGenomeSelection CleanConfidenceBudget

def statK : ℕ := 1000000
def workK : ℕ := 16
def sampleK : ℝ := 60000000

theorem pow_two_quadratic (k : ℕ) : (k+1)^2≤4*2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk|hk
    · interval_cases k <;> norm_num
    · rw [pow_succ 2 k]
      have hstep : (k+2)^2≤2*(k+1)^2 := by
        nlinarith
      have hi := Nat.mul_le_mul_left 2 ih
      nlinarith

theorem log_square (x : ℕ) (hx : x≠0) :
    (Nat.log 2 x+1)^2≤4*x := by
  exact (pow_two_quadratic (Nat.log 2 x)).trans
    (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hx))

/-- The expensive branch is not cut off by the work guard on a good
large-generator event: its candidate bound is at most twice G. -/
theorem large_work_success (G L n hmax Ecard : ℕ)
    (hL : 2≤L) (hLG : L≤G) (hG : G^2≤n)
    (hh : hmax≤2*G) (hE : Ecard≤G) :
    largeWorkGuard hmax Ecard (Nat.log 2 (n+L+2)+1) n L workK := by
  let k := Nat.log 2 (n+L+2)+1
  have hGn : G≤n := by nlinarith
  have hn2 : 2≤n := by omega
  have hk : k^2≤12*n := by
    have h := log_square (n+L+2) (by omega)
    dsimp [k]
    omega
  have hcross : 2*G*k≤13*n := by nlinarith
  have hmul := Nat.mul_le_mul hh (show Ecard+k≤G+k by omega)
  unfold largeWorkGuard workK
  change hmax*(Ecard+k)≤16*n*L
  calc
    _ ≤ 2*G*(G+k) := hmul
    _ ≤ 15*n := by nlinarith
    _ ≤ _ := by
      have h := Nat.mul_le_mul_left n (show 15≤16*L by omega)
      nlinarith

theorem scale_ge_G (G L : ℕ) (hL : 0<L) (hLG : L<G) :
    (G:ℝ)≤ scale G L := by
  have h := scale_ge_gr G L hL hLG.le
  have hr : (1:ℝ)≤((G-L:ℕ):ℝ) := by exact_mod_cast (show 1≤G-L by omega)
  exact (by simpa using mul_le_mul_of_nonneg_left hr (show 0≤(G:ℝ) by positivity) :
    (G:ℝ)≤(G:ℝ)*((G-L:ℕ):ℝ)).trans h

/-- One sufficient total sample budget pays both training and holdout
block constants. Floors in the three-block split are accounted for. -/
theorem block_budget (G L n t : ℕ) (hL : 2≤L) (hLG : L<G) (ht : 1≤t)
    (hn : sampleK*scale G L*(t:ℝ)≤n) :
    15000000*scale G L*(t:ℝ)≤(n/3:ℕ) ∧
    15000000*scale G L*(t:ℝ)≤(n-2*(n/3):ℕ) := by
  have hG := scale_ge_G G L (by omega) hLG
  have htR : (1:ℝ)≤t := by exact_mod_cast ht
  have hG1 : (1:ℝ)≤G := by exact_mod_cast (show 1≤G by omega)
  have hf1 : 1≤ scale G L := hG1.trans hG
  have hft : 1≤ scale G L*(t:ℝ) := by nlinarith
  have hn12 : 12≤n := by
    have h : (12:ℝ)≤n := by unfold sampleK at hn; nlinarith
    exact_mod_cast h
  have hfloor : n≤4*(n/3) := by omega
  have hfloorR : (n:ℝ)≤4*((n/3:ℕ):ℝ) := by exact_mod_cast hfloor
  have hbudget : 15000000*scale G L*(t:ℝ)≤(n/3:ℕ) := by
    unfold sampleK at hn
    linarith
  have htail : n/3≤n-2*(n/3) := by omega
  exact ⟨hbudget,hbudget.trans (by exact_mod_cast htail)⟩

/-- The near generator has enough pairs and its input-derived radius
includes the true length. -/
theorem near_guard_success (G L n t : ℕ) (hL : 2≤L) (hLG : L<G)
    (hnear : 2*G≤3*L) (ht : 1≤t) (hn : sampleK*scale G L*(t:ℝ)≤n) :
    G-L≤nearRmax L n t ∧ 2*nearQ t≤n/3 := by
  have hg := scale_ge_gr G L (by omega) hLG.le
  have htR : (1:ℝ)≤t := by exact_mod_cast ht
  have hLr : (L:ℝ)≤G := by exact_mod_cast hLG.le
  have hgr : (L:ℝ)*((G-L:ℕ):ℝ)≤ scale G L := by
    exact (mul_le_mul_of_nonneg_right hLr (by positivity)).trans hg
  have hlt : 0<L*t := Nat.mul_pos (by omega) (by omega)
  have hrt : (G-L)*(L*t)≤n := by
    have h : ((G-L:ℕ):ℝ)*((L:ℝ)*(t:ℝ))≤n := by
      unfold sampleK at hn
      have hm := mul_le_mul_of_nonneg_right hgr (show 0≤(t:ℝ) by positivity)
      have hf : 0≤ scale G L*(t:ℝ) := by
        unfold scale
        positivity
      nlinarith
    exact_mod_cast h
  have hblock := (block_budget G L n t hL hLG ht hn).1
  have hG := scale_ge_G G L (by omega) hLG
  have hg1 : (1:ℝ)≤ scale G L := by
    have hh : (1:ℝ)≤G := by exact_mod_cast (show 1≤G by omega)
    exact hh.trans hG
  have ht64 : 64*t≤n/3 := by
    have h : (64:ℝ)*(t:ℝ)≤(n/3:ℕ) := by nlinarith
    exact_mod_cast h
  exact ⟨Nat.le_min.mpr ⟨by omega,(Nat.le_div_iff_mul_le hlt).mpr hrt⟩,by unfold nearQ; omega⟩

/-- Large-statistical guard adequacy for a far truth. -/
theorem far_stat_success (G L n t : ℕ) (hL : 2≤L) (hLG : L<G)
    (hfar : 3*L≤2*G) (ht : 1≤t) (hn : sampleK*scale G L*(t:ℝ)≤n) :
    largeStatGuard n L t statK ∧ 180000*(G:ℝ)^2*(t:ℝ)≤(n/3:ℕ) := by
  have hb := (block_budget G L n t hL hLG ht hn).1
  have hs := scale_far G L (by omega) hfar
  have hLr : (L:ℝ)≤G := by exact_mod_cast hLG.le
  have hl2 : (L:ℝ)^2≤(G:ℝ)^2 := by gcongr
  have hm := mul_le_mul_of_nonneg_right hs (show 0≤(t:ℝ) by positivity)
  have ht0 : 0≤(t:ℝ) := by positivity
  have hh : 180000*(G:ℝ)^2*(t:ℝ)≤(n/3:ℕ) := by nlinarith
  have hl : (1000000:ℝ)*(L:ℝ)^2*(t:ℝ)≤(n/3:ℕ) := by
    have h := mul_le_mul_of_nonneg_right hl2 ht0
    nlinarith
  refine ⟨?_,hh⟩
  unfold largeStatGuard statK
  exact_mod_cast hl

/-- If the large branch is enabled for a near truth, its own statistical
guard already pays for global accuracy and coverage. -/
theorem near_stat_success (G L n t : ℕ) (hnear : 2*G≤3*L)
    (hguard : largeStatGuard n L t statK) :
    180000*(G:ℝ)^2*(t:ℝ)≤(n/3:ℕ) := by
  have h : (2:ℝ)*G≤3*(L:ℝ) := by exact_mod_cast hnear
  have hs : 4*(G:ℝ)^2≤9*(L:ℝ)^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hs (show 0≤(t:ℝ) by positivity)
  unfold largeStatGuard statK at hguard
  have hg : (1000000:ℝ)*(L:ℝ)^2*(t:ℝ)≤(n/3:ℕ) := by exact_mod_cast hguard
  nlinarith

#print axioms large_work_success
#print axioms block_budget
#print axioms near_guard_success
#print axioms far_stat_success
#print axioms near_stat_success
end AssemblyP1.CleanGuardSuccess
