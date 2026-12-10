import AssemblyP1.CleanRAMPayloadRead

/-! The source payload table is observed only through Option.getD
(0,false). Store precisely these decoded two-word cells, including
the default for absent IDs. No presence marker is needed. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMPayloadScatter
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMReachMarks (boolWord)
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
open CleanIndexedOverwrite
variable {w : ℕ}

abbrev Payload := ℕ × Bool

def CellsAt (s : State w) (base : ℕ) (a : Array (Option Payload)) : Prop :=
  ∀ i<a.size,
    s.mem (encode w (base+2*i))=encode w (a[i]!.getD (0,false)).1 ∧
    s.mem (encode w (base+2*i+1))=encode w (boolWord (a[i]!.getD (0,false)).2)

theorem empty_cells (s : State w) (base K : ℕ)
    (hz : ∀ i<2*K,s.mem (encode w (base+i))=encode w 0) :
    CellsAt s base (Array.replicate K (none : Option Payload)) := by
  intro i hi
  have h : i<K := by simpa using hi
  rw [getElem!_pos (Array.replicate K (none : Option Payload)) i hi]
  simp only [Array.getElem_replicate,Option.getD_none,boolWord]
  exact ⟨hz (2*i) (by omega),hz (2*i+1) (by omega)⟩

theorem update_cells (s t : State w) (base : ℕ) (a : Array (Option Payload))
    (id : ℕ) (p : Payload) (_hk : id<a.size)
    (hm : CellsAt s base a) (hf : base+2*a.size<2^w)
    (h0 : t.mem (encode w (base+2*id))=encode w p.1)
    (h1 : t.mem (encode w (base+2*id+1))=encode w (boolWord p.2))
    (hframe : ∀ x,Outside x (base+2*id) 2 → t.mem x=s.mem x) :
    CellsAt t base (update a (id,p)) := by
  intro i hi
  have hi' : i<a.size := by simpa using hi
  rw [update_at _ _ _ hi']
  by_cases he : id=i
  · subst i
    simpa using And.intro h0 h1
  · rw [ite_eq_right he]
    have old := hm i hi'
    constructor
    · rw [hframe _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
      exact old.1
    · rw [hframe _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
      exact old.2

def addresses : List Arith :=
  [.imm 7 2,.bin .mul 5 8 7,.bin .add 5 14 5,.imm 7 1,.bin .add 6 5 7]
def writes : List Instr := [.store 5 9,.store 6 13]
def code : Code := .seq (block (addresses.map Arith.instr)) (block writes)

theorem scatter_preserves (r : Reg) (h : r∉[(5 : Reg),6,7]) :
    preserves r code := by
  simp only [List.mem_cons,not_or] at h
  simp [code,addresses,writes,block,preserves,preservesInstr,Arith.instr,h.1,h.2.1,h.2.2]

theorem scatter_runs (s : State w) (base id : ℕ) (p : Payload)
    (a : Array (Option Payload)) (hk : id<a.size)
    (h14 : regVal s 14=base) (h8 : regVal s 8=id)
    (h9 : regVal s 9=p.1) (h13 : regVal s 13=boolWord p.2)
    (hm : CellsAt s base a) (hf : base+2*a.size<2^w) :
    ∃ t,Runs code s t 17 ∧ CellsAt t base (update a (id,p)) ∧
      (∀ x,Outside x (base+2*id) 2 → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hsafe : Safe w addresses (regVal s) := by
    simp [addresses,Safe,Arith.result,Arith.update,Arith.dst,natEval,h14,h8,
      show 2<2^w by omega,show 1<2^w by omega,show id*2<2^w by omega,
      show base+id*2<2^w by omega,show base+id*2+1<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines addresses s hsafe
  have hu5 : regVal u 5=base+2*id := by
    rw [hur]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h14,h8,Nat.mul_comm]
  have hu6 : regVal u 6=base+2*id+1 := by
    rw [hur]; simp [addresses,calculate,Arith.result,Arith.update,Arith.dst,natEval,h14,h8,Nat.mul_comm]
  have hu9 : regVal u 9=p.1 := by
    rw [hur]; simp [addresses,calculate,Arith.update,Arith.dst,h9]
  have hu13 : regVal u 13=boolWord p.2 := by
    rw [hur]; simp [addresses,calculate,Arith.update,Arith.dst,h13]
  let t := execBlock writes u
  have ht : Runs (block writes) u t 5 := block_runs _ _
  have hmem : t.mem=Function.update
      (Function.update s.mem (encode w (base+2*id)) (encode w p.1))
      (encode w (base+2*id+1)) (encode w (boolWord p.2)) := by
    change Function.update (Function.update u.mem (u.get 5) (u.get 9)) (u.get 6) (u.get 13)=_
    rw [hum,get_of_regVal u 5 _ hu5 (by omega),get_of_regVal u 6 _ hu6 (by omega),
      get_of_regVal u 9 _ hu9 (hu9 ▸ (u.get 9).isLt),get_of_regVal u 13 _ hu13 (hu13 ▸ (u.get 13).isLt)]
  have hframe (x : Word w) (hx : Outside x (base+2*id) 2) : t.mem x=s.mem x := by
    have hn0 : x≠encode w (base+2*id) := by
      intro he
      have hv := congrArg Fin.val he
      rw [encode_exact _ _ (by omega)] at hv
      unfold Outside at hx
      omega
    have hn1 : x≠encode w (base+2*id+1) := by
      intro he
      have hv := congrArg Fin.val he
      rw [encode_exact _ _ (by omega)] at hv
      unfold Outside at hx
      omega
    rw [hmem,Function.update_of_ne hn1,Function.update_of_ne hn0]
  have hnew0 : t.mem (encode w (base+2*id))=encode w p.1 := by
    have hn : encode w (base+2*id)≠encode w (base+2*id+1) := by
      intro he
      have hv := congrArg Fin.val he
      rw [encode_exact _ _ (by omega),encode_exact _ _ (by omega)] at hv
      omega
    rw [hmem,Function.update_of_ne hn,Function.update_self]
  have hnew1 : t.mem (encode w (base+2*id+1))=encode w (boolWord p.2) := by
    rw [hmem,Function.update_self]
  exact ⟨t,Runs.seq hu ht,update_cells s t base a id p hk hm hf hnew0 hnew1 hframe,
    hframe,hub⟩

#print axioms scatter_runs
end AssemblyP1.CleanRAMPayloadScatter
