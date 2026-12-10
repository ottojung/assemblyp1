import AssemblyP1.CleanSuffixRAMBucketBuild

/-! The constant-time threshold label choice, using the already processed
shorter suffix-link parent only when that parent's label is needed. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMLabelChoice
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMRegisterFrame
open CleanSuffixLinkThreshold CleanSuffixBatch CleanSuffixRAMForest
open CleanSuffixRAMBucketMem
variable {w K : ℕ}

def LabelAt (s : State w) (labels : ℕ) (F : LinkForest K) (ell : ℕ) (v : Fin K) : Prop :=
  s.mem (encode w (labels+v.val))=encode w (F.threshold v ell).val

def BelowAt (s : State w) (labels : ℕ) (F : LinkForest K) (ell len : ℕ) : Prop :=
  ∀ v,F.len v< len → LabelAt s labels F ell v

theorem formula (F : LinkForest K) (ell : ℕ) (v : Fin K) :
    F.threshold v ell =
      if ell=0 ∨ F.len v< ell then F.root
      else if F.len (F.link v)< ell then v else F.threshold (F.link v) ell := by
  split_ifs with hz hs
  · rcases hz with he|he
    · subst ell; exact F.threshold_zero v
    · unfold LinkForest.threshold
      rw [dite_eq_right (by omega : ¬ell≤ F.len v)]
  · exact F.threshold_eq_self hs (by omega)
  · have hv : v≠F.root := by
      intro he
      subst v
      rw [F.len_root] at hz
      omega
    have hp := F.len_link_lt v hv
    symm
    apply F.threshold_unique
    · have hh := F.threshold_spec (v := F.link v) (ell := ell) (by omega)
      exact ⟨F.ancestor_trans hh.1 (F.ancestor_link v),hh.2⟩
    · exact F.threshold_spec (by omega)

def flags : List Arith := [.bin .lt 10 27 30,.bin .lt 11 8 30]
def rootCode : Code := .prim (.imm 9 0)
def selfCode : Code := .prim (.mov 9 0)
def parentCode : Code := .seq (.prim (.bin .add 5 29 7)) (.prim (.load 9 5))
def choose : Code := .branch 30 (.branch 10 rootCode (.branch 11 selfCode parentCode)) rootCode
def code : Code := .seq (block (flags.map Arith.instr)) choose

structure Ready (s : State w) (labels ell : ℕ) (F : LinkForest K) (v : Fin K) : Prop where
  current : regVal s 0=v.val
  parent : regVal s 7=(F.link v).val
  parentLen : regVal s 8=F.len (F.link v)
  len : regVal s 27=F.len v
  table : regVal s 29=labels
  threshold : regVal s 30=ell

theorem parent_runs (s : State w) (labels : ℕ) (F : LinkForest K) (ell : ℕ) (v : Fin K)
    (hf : labels+K<2^w) (hr : Ready s labels ell F v) (hm : LabelAt s labels F ell (F.link v)) :
    ∃ t,Runs parentCode s t 3 ∧ regVal t 9=(F.threshold (F.link v) ell).val ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hp := (F.link v).isLt
  have hl := (F.threshold (F.link v) ell).isLt
  let u := (Instr.bin .add 5 29 7).exec s
  let t := (Instr.load 9 5).exec u
  have h5 : regVal u 5=labels+(F.link v).val := by
    change (CleanRAMArithmetic.add (s.get 29) (s.get 7)).val=_
    rw [add_exact _ _ (by change regVal s 29+regVal s 7<2^w; rw [hr.table,hr.parent]; omega)]
    change regVal s 29+regVal s 7=_
    rw [hr.table,hr.parent]
  have h9 : regVal t 9=(F.threshold (F.link v) ell).val := by
    change regVal (u.put 9 (u.mem (u.get 5))) 9=_
    rw [at_put_same,get_of_regVal u 5 _ h5 (by omega)]
    change (s.mem (encode w (labels+(F.link v).val))).val=_
    rw [hm,encode_exact _ _ (by omega)]
  exact ⟨t,Runs.seq (Runs.prim _ _) (Runs.prim _ _),h9,rfl,rfl⟩

theorem root_runs (s : State w) (F : LinkForest K) (hroot : F.root.val=0) :
    ∃ t,Runs rootCode s t 1 ∧ regVal t 9=F.root.val ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let t := (Instr.imm 9 0).exec s
  refine ⟨t,Runs.prim _ _,?_,rfl,rfl⟩
  simp [t,Instr.exec,hroot,encode_exact _ _ (by positivity : 0<2^w)]

theorem choose_runs (s : State w) (labels ell : ℕ) (F : LinkForest K) (v : Fin K)
    (hr : Ready s labels ell F v) (hroot : F.root.val=0)
    (hf : labels+K<2^w) (hm : BelowAt s labels F ell (F.len v))
    (h10 : regVal s 10=(if F.len v< ell then 1 else 0))
    (h11 : regVal s 11=(if F.len (F.link v)< ell then 1 else 0)) :
    ∃ t k,Runs choose s t k ∧ k≤6 ∧ regVal t 9=(F.threshold v ell).val ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  rw [formula]
  by_cases hz : ell=0
  · obtain ⟨t,ht,h9,htm,htb⟩ := root_runs s F hroot
    exact ⟨t,2,Runs.no (hr.threshold.trans hz) ht,by decide,by simpa [hz] using h9,htm,htb⟩
  · have hg : (s.get 30).val≠0 := by change regVal s 30≠0; rwa [hr.threshold]
    by_cases hs : F.len v< ell
    · obtain ⟨t,ht,h9,htm,htb⟩ := root_runs s F hroot
      have hgo : (s.get 10).val≠0 := by change regVal s 10≠0; simp [h10,hs]
      exact ⟨t,3,Runs.yes hg (Runs.yes hgo ht),by decide,by simpa [hs] using h9,htm,htb⟩
    · have hgo : (s.get 10).val=0 := by change regVal s 10=0; simp [h10,hs]
      by_cases hp : F.len (F.link v)< ell
      · let t := (Instr.mov 9 0).exec s
        have h9 : regVal t 9=v.val := by
          change regVal (s.put 9 (s.get 0)) 9=_
          rw [at_put_same]
          exact hr.current
        have hgp : (s.get 11).val≠0 := by change regVal s 11≠0; simp [h11,hp]
        exact ⟨t,4,Runs.yes hg (Runs.no hgo (Runs.yes hgp (Runs.prim _ _))),by decide,
          by simpa [hz,hs,hp] using h9,rfl,rfl⟩
      · have hv : v≠F.root := by
          intro he
          subst v
          rw [F.len_root] at hs
          omega
        have hlt := F.len_link_lt v hv
        obtain ⟨t,ht,h9,htm,htb⟩ := parent_runs s labels F ell v hf hr (hm _ hlt)
        have hgp : (s.get 11).val=0 := by change regVal s 11=0; simp [h11,hp]
        exact ⟨t,6,Runs.yes hg (Runs.no hgo (Runs.no hgp ht)),by decide,
          by simpa [hz,hs,hp] using h9,htm,htb⟩

theorem flags_runs (s : State w) (labels ell : ℕ) (F : LinkForest K) (v : Fin K)
    (hr : Ready s labels ell F v) (hw : 1<2^w) :
    ∃ t,Runs (block (flags.map Arith.instr)) s t 5 ∧ Ready t labels ell F v ∧
      regVal t 10=(if F.len v< ell then 1 else 0) ∧
      regVal t 11=(if F.len (F.link v)< ell then 1 else 0) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w flags (regVal s) := by
    simp [flags,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.len,hr.threshold,hr.parentLen]
    all_goals split_ifs <;> omega
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines flags s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,hm,hb⟩ <;> rw [hreg] <;>
    simp [flags,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.current,hr.parent,hr.parentLen,hr.len,hr.table,hr.threshold]

theorem choice_runs (s : State w) (labels ell : ℕ) (F : LinkForest K) (v : Fin K)
    (hr : Ready s labels ell F v) (hroot : F.root.val=0)
    (hf : labels+K<2^w) (hw : 1<2^w) (hm : BelowAt s labels F ell (F.len v)) :
    ∃ t k,Runs code s t k ∧ k≤12 ∧ regVal t 9=(F.threshold v ell).val ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hu10,hu11,hum,hub⟩ := flags_runs s labels ell F v hr hw
  have hmu : BelowAt u labels F ell (F.len v) := by
    intro q hq
    unfold LabelAt
    rw [hum]
    exact hm q hq
  obtain ⟨t,k,ht,hk,h9,htm,htb⟩ := choose_runs u labels ell F v hur hroot hf hmu hu10 hu11
  exact ⟨t,1+5+k,Runs.seq hu ht,by omega,h9,htm.trans hum,htb.trans hub⟩

#print axioms formula
#print axioms choice_runs
end AssemblyP1.CleanSuffixRAMLabelChoice
