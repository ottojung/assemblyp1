import AssemblyP1.CleanRAMACFail

/-! Commit the newly computed failure link to its own output row.
The previous rows are unchanged; the four transition cells are
deliberately left to the next construction stage. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMACFailStore
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMNumeric CleanRAMRegisterFrame CleanACBuild CleanRAMACRowRead CleanRAMACFail

def code : Code := .seq CleanRAMACFail.code (.prim (.store 3 4))

theorem fail_preserves (r : Reg) (h4 : r≠4) (h5 : r≠5) (h6 : r≠6) (h7 : r≠7) :
    preserves r CleanRAMACFail.code := by
  simp [CleanRAMACFail.code,nonrootCode,deepCode,offsetZero,lastAddress,
    CleanRAMACRowRead.code,addressCode,Arith.instr,block,preserves,preservesInstr,h4,h5,h6,h7]

theorem fail_store_runs {w N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (s : State w) (raw base i : ℕ) (hi : i < N)
    (hm : PrefixAt s base (buildRows nodes i))
    (hspace : base+5*N<2^w) (hraw : raw+1<2^w) (hw : 5<2^w)
    (hh : HeaderAt s raw (nodes i))
    (h0 : regVal s 0=raw) (h1 : regVal s 1=base)
    (h2 : regVal s 2=i) (h3 : regVal s 3=base+5*i) (h8 : regVal s 8=5) :
    ∃ t k, Runs code s t k ∧ k≤43 ∧
      t.mem (encode w (base+5*i))=encode w (failFor nodes (buildRows nodes i) i) ∧
      PrefixAt t base (buildRows nodes i) ∧
      (∀ a : Word w,a≠encode w (base+5*i) → t.mem a=s.mem a) ∧
      t.bits=s.bits := by
  obtain ⟨u,k,hu,hk,hu4,hum,hub⟩ :=
    fail_runs hT s raw base i hi hm hspace hraw hw hh h0 h1 h2 h8
  have hu3 : regVal u 3=base+5*i :=
    (congrArg Fin.val (run_frame (r:=3) hu (fail_preserves 3 (by decide) (by decide) (by decide) (by decide)))).trans h3
  have haddr : u.get 3=encode w (base+5*i) := get_of_regVal u 3 _ hu3 (by omega)
  let t := (Instr.store 3 4).exec u
  have hrun : Runs code s t (1+k+1) := Runs.seq hu (Runs.prim _ _)
  have hnew : t.mem (encode w (base+5*i))=encode w (failFor nodes (buildRows nodes i) i) := by
    change (u.write (u.get 3) (u.get 4)).mem _=_
    rw [haddr,mem_write_same,hu4]
  have hf (a : Word w) (ha : a≠encode w (base+5*i)) : t.mem a=s.mem a := by
    change (u.write (u.get 3) (u.get 4)).mem a=_
    rw [haddr,mem_write_other _ _ _ _ ha,hum]
  have hp : PrefixAt t base (buildRows nodes i) := by
    intro j off
    have hj : j.val < i := lt_of_lt_of_eq j.isLt (buildRows_size _ _)
    have hoff := off.isLt
    have hne : encode w (base+5*j.val+off.val)≠encode w (base+5*i) := by
      intro he
      have hv := congrArg Fin.val he
      rw [encode_exact _ _ (by omega),encode_exact _ _ (by omega)] at hv
      omega
    rw [hf _ hne]
    exact hm j off
  exact ⟨t,_,hrun,by omega,hnew,hp,hf,hub⟩

#print axioms fail_store_runs
end AssemblyP1.CleanRAMACFailStore
