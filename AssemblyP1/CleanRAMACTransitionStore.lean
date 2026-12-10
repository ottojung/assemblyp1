import AssemblyP1.CleanRAMACTransition

/-! Store one computed transition into the current row. No prior
row or sibling field is modified. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMACTransitionStore
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement CleanACBuild
open CleanRAMACRowRead CleanRAMACTransition

def storeCode : Code := .seq (.prim (.bin .add 12 3 7)) (.prim (.store 12 4))
def code : Code := .seq CleanRAMACTransition.code storeCode

theorem transition_preserves (r : Reg) (hr : r≠4 ∧ r≠5 ∧ r≠6 ∧ r≠11 ∧ r≠13) :
    preserves r CleanRAMACTransition.code := by
  rcases hr with ⟨h4,h5,h6,h11,h13⟩
  simp [CleanRAMACTransition.code,loadChild,childAddress,present,missing,
    CleanRAMACRowRead.code,addressCode,Arith.instr,block,preserves,preservesInstr,
    h4,h5,h6,h11,h13]

theorem code_preserves (r : Reg) (hr : r≠4 ∧ r≠5 ∧ r≠6 ∧ r≠11 ∧ r≠12 ∧ r≠13) :
    preserves r code := by
  refine ⟨transition_preserves r ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.2⟩,?_⟩
  simp [storeCode,preserves,preservesInstr,hr.2.2.2.2.1]

theorem store_runs {w : ℕ} (s : State w) (row off : ℕ) (v : Word w)
    (hw : row+off<2^w) (h3 : regVal s 3=row) (h7 : regVal s 7=off) (h4 : s.get 4=v) :
    ∃ t,Runs storeCode s t 3 ∧ t.mem (encode w (row+off))=v ∧
      (∀ a : Word w,a≠encode w (row+off) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let u := (Instr.bin .add 12 3 7).exec s
  let t := (Instr.store 12 4).exec u
  have hu12 : regVal u 12=row+off := by
    change (CleanRAMArithmetic.add (s.get 3) (s.get 7)).val=_
    rw [add_exact _ _ (by change regVal s 3+regVal s 7<2^w; omega)]
    exact congrArg₂ (·+·) h3 h7
  have haddr := get_of_regVal u 12 _ hu12 hw
  have hu4 : u.get 4=v := by simpa [u,Instr.exec,get_put_other] using h4
  have hrun : Runs storeCode s t 3 := Runs.seq (Runs.prim _ _) (Runs.prim _ _)
  refine ⟨t,hrun,?_,?_,rfl⟩
  · change (u.write (u.get 12) (u.get 4)).mem _=_
    rw [haddr,mem_write_same,hu4]
  · intro a ha
    change (u.write (u.get 12) (u.get 4)).mem a=_
    rw [haddr,mem_write_other _ _ _ _ ha]
    rfl

theorem transition_store_runs {w N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (s : State w) (raw base i : ℕ) (a : Letter) (hi : i<N)
    (hp : PrefixAt s base (buildRows nodes i)) (hc : ChildAt s raw (nodes i))
    (hspace : base+5*N<2^w) (hraw : raw+6<2^w)
    (h0 : regVal s 0=raw) (h1 : regVal s 1=base) (h2 : regVal s 2=i)
    (h3 : regVal s 3=base+5*i)
    (h7 : regVal s 7=1+a.val) (h8 : regVal s 8=5)
    (h10 : regVal s 10=failFor nodes (buildRows nodes i) i) :
    ∃ t k,Runs code s t k ∧ k≤27 ∧
      t.mem (encode w (base+5*i+(1+a.val)))=
        encode w ((rowFor nodes (buildRows nodes i) i).go.get a) ∧
      (∀ x : Word w,x≠encode w (base+5*i+(1+a.val)) → t.mem x=s.mem x) ∧
      t.bits=s.bits := by
  obtain ⟨u,k,hu,hk,hu4,hum,hub⟩ :=
    transition_runs hT s raw base i a hi hp hc hspace hraw h0 h1 h2 h7 h8 h10
  have hu3 : regVal u 3=base+5*i :=
    (congrArg Fin.val (run_frame hu (transition_preserves 3 (by decide)))).trans h3
  have hu7 : regVal u 7=1+a.val :=
    (congrArg Fin.val (run_frame hu (transition_preserves 7 (by decide)))).trans h7
  obtain ⟨t,ht,htm,htf,htb⟩ :=
    store_runs u (base+5*i) (1+a.val) _ (by have := a.isLt; omega) hu3 hu7 hu4
  exact ⟨t,1+k+3,Runs.seq hu ht,by omega,htm,
    fun x hx => (htf x hx).trans (congrFun hum x),htb.trans hub⟩

#print axioms transition_store_runs
end AssemblyP1.CleanRAMACTransitionStore

