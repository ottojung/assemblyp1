import AssemblyP1.CleanSuffixRAMLabelStep

/-! Traverse one length bucket using its actual next pointers. Every
label write is correct and previously processed shorter states persist. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMLabelChain
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMRegisterFrame
open CleanSuffixLinkThreshold CleanSuffixRAMForest CleanSuffixRAMBucketMem
open CleanSuffixRAMLabelChoice CleanSuffixRAMLabelRead CleanSuffixRAMLabelStep
open CleanRAMCopy (Outside)
variable {w K : ℕ}

def code : Code := .loop 18 CleanSuffixRAMLabelStep.body

theorem preserves_outer (r : Reg)
    (h0 : r≠0) (h5 : r≠5) (h6 : r≠6) (h7 : r≠7) (h8 : r≠8)
    (h9 : r≠9) (h10 : r≠10) (h11 : r≠11) (h18 : r≠18) :
    preserves r code := body_preserves r h0 h5 h6 h7 h8 h9 h10 h11 h18

set_option maxHeartbeats 1000000 in
theorem loop_runs (s : State w) (base next labels ell len M : ℕ) (F : LinkForest K)
    (xs : List (Fin K)) (hr : Input s base next labels ell len (headVal xs))
    (hroot : F.root.val=0) (hf : base+8*K<2^w) (hn : next+K<2^w) (hl : labels+K<2^w)
    (hsep : next+K≤ labels ∨ labels+K≤ next)
    (hsf : base+8*K≤ labels ∨ labels+K≤ base)
    (hm : ForestAt s base F) (hlen : ∀ q,F.len q≤M) (hM : M<2^w)
    (hxs : ∀ v∈xs,F.len v=len)
    (hb : BelowAt s labels F ell len) (hc : ChainAt s.mem next xs) :
    ∃ t k,Runs code s t k ∧ k≤59*xs.length+1 ∧
      Input t base next labels ell len 0 ∧ ForestAt t base F ∧
      BelowAt t labels F ell len ∧ (∀ v∈xs,LabelAt t labels F ell v) ∧
      (∀ x,(∀ v∈xs,x≠encode w (labels+v.val)) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  induction xs generalizing s with
  | nil =>
    exact ⟨s,1,Runs.done hr.chain,by simp,hr,hm,hb,by simp,fun _ _=>rfl,rfl⟩
  | cons v vs ih =>
    have hv := v.isLt
    have hvlen : F.len v=len := hxs v (by simp)
    have hrv : Input s base next labels ell (F.len v) (v.val+1) := by
      rw [hvlen]
      exact hr
    obtain ⟨u,j,hu,hj,hur,hul,huf,hub⟩ :=
      body_runs s base next labels ell M F v vs hrv hroot hf hn hl hsep hm hlen hM
        (hvlen.symm ▸ hb) hc
    have hur' : Input u base next labels ell len (headVal vs) := hvlen ▸ hur
    have hum : ForestAt u base F := by
      apply frame s u base F hm
      intro i hi
      apply huf
      exact addr_ne _ _ (by omega) (by omega) (by omega)
    have hubelow : BelowAt u labels F ell len := by
      intro q hq
      have hqv : q.val≠v.val := by
        intro he
        have he' := Fin.ext he
        rw [he',hvlen] at hq
        omega
      unfold LabelAt
      rw [huf _ (addr_ne _ _ (by have := q.isLt; omega) (by omega) (by omega))]
      exact hb q hq
    have huc : ChainAt u.mem next vs := by
      apply chain_frame s.mem u.mem next _ hc.2
      intro q _
      have hq := q.isLt
      exact huf _ (addr_ne _ _ (by omega) (by omega) (by omega))
    obtain ⟨t,k,ht,hk,htr,htm,htbelow,htlabels,htf,htb⟩ :=
      ih u hur' hum (fun q hq=>hxs q (by simp [hq])) hubelow huc
    have hg : (s.get 18).val≠0 := by change regVal s 18≠0; rw [hr.chain]; simp [headVal]
    refine ⟨t,1+j+k,Runs.more hg hu ht,by simp only [List.length_cons]; omega,
      htr,htm,htbelow,?_,?_,htb.trans hub⟩
    · intro q hq
      rcases List.mem_cons.mp hq with he|hq
      · subst q
        by_cases hv' : v∈vs
        · exact htlabels v hv'
        · unfold LabelAt
          rw [htf]
          · exact hul
          · intro q hq
            have hne : v.val≠q.val := by
              intro he
              have he' := Fin.ext he
              exact hv' (he'.symm ▸ hq)
            exact addr_ne _ _ (by omega) (by have := q.isLt; omega) (by omega)
      · exact htlabels q hq
    · intro x hx
      rw [htf _ (fun q hq=>hx q (by simp [hq])),huf _ (hx v (by simp))]

#print axioms loop_runs
end AssemblyP1.CleanSuffixRAMLabelChain
