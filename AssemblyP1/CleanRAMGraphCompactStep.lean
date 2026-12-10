import AssemblyP1.CleanRAMGraphCompactEmit

/-! The branch on the actual encoded pointer skips empty cells.
Every iteration advances the input row and dictionary ID. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphCompactStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMPlacement CleanRAMGraphCells CleanRAMGraphCompactEmit CleanFixedTrie ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def advance : List Arith := [.imm 4 4,.bin .add 23 23 4,.imm 4 1,.bin .add 25 25 4,.bin .sub 26 26 4]
def choose : Code := .seq (.prim (.load 5 23)) (.branch 5 CleanRAMGraphCompactEmit.code .skip)
def body : Code := .seq choose (block (advance.map Arith.instr))

theorem advance_runs (s : State w) (src dst i left emitted : ℕ)
    (hr : Ready s src dst i (left+1) emitted)
    (hs : src+4<2^w) (hi : i+1<2^w) (hw : 4<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 11 ∧
      Ready t (src+4) dst (i+1) left emitted ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 26).isLt
    change regVal s 26<2^w at h
    rw [hr.count] at h
    omega
  have hsafe : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.source,hr.index,hr.count,
      hs,hi,hw,show 1<2^w by omega,hl]
  obtain ⟨t,ht,htr,hm,hb⟩ := block_refines advance s hsafe
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [htr] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.source,hr.dest,hr.index,hr.count,hr.emittedReg]

def size (p : Option (DNARead L × Entry)) : ℕ := if p.isSome then 1 else 0

theorem body_runs (s : State w) (src dst i left emitted lo hi : ℕ)
    (p : Option (DNARead L × Entry)) (hr : Ready s src dst i (left+1) emitted)
    (hc : CellAt s lo hi src p) (hid : ∀ q,p=some q → q.2.id=i)
    (hs : src+4≤ dst) (hfit : dst+5*size p<2^w)
    (hinput : hi≤ dst) (he : emitted+size p<2^w) (hi' : i+1<2^w) (hw : 4<2^w) :
    ∃ t k,Runs body s t k ∧ k≤86 ∧
      Ready t (src+4) (dst+5*size p) (i+1) left (emitted+size p) ∧
      (∀ q,p=some q → EdgeAt t lo hi dst q) ∧
      (∀ a,Outside a dst (5*size p) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let u := (Instr.load 5 23).exec s
  have hu : Runs (.prim (.load 5 23)) s u 1 := Runs.prim _ _
  have hur : Ready u src dst i (left+1) emitted :=
    ⟨hr.source,hr.dest,hr.index,hr.count,hr.emittedReg⟩
  have hu5 : u.get 5=s.mem (encode w src) := by
    simp [u,Instr.exec,get_of_regVal s 23 _ hr.source (by omega)]
  cases p with
  | none =>
    have hg : (u.get 5).val=0 := by rw [hu5,hc,encode_exact _ _ (by omega)]
    have hchoose : Runs choose s u 4 := Runs.seq hu (Runs.no hg (Runs.skip _))
    obtain ⟨t,ht,htr,hm,hb⟩ := advance_runs u src dst i left emitted hur (by omega) hi' hw
    exact ⟨t,16,Runs.seq hchoose ht,by decide,by simpa [size] using htr,
      fun q h=>by contradiction,fun a _=>congrFun hm a,hb⟩
  | some q =>
    have hg : (u.get 5).val≠0 := by
      obtain ⟨ptr,_,hp,hm,_,_,_,_⟩ := hc
      have hpos : ptr+1<2^w := by
        have : 5*size (some q)=5 := rfl
        omega
      rw [hu5,hm,encode_exact _ _ hpos]
      omega
    have hsize : size (some q)=1 := rfl
    obtain ⟨v,hv,hvr,hve,hvf,hvb⟩ :=
      emit_runs u src dst i (left+1) emitted lo hi q hur hc (hid q rfl) hs
        (by simpa [hsize] using hfit) hinput (by simpa [hsize] using he)
    have hchoose : Runs choose s v 74 := Runs.seq hu (Runs.yes hg hv)
    obtain ⟨t,ht,htr,hm,hb⟩ := advance_runs v src (dst+5) i left (emitted+1) hvr (by omega) hi' hw
    have hEdge : EdgeAt t lo hi dst q := by
      refine ⟨?_,?_⟩
      · apply cell_frame v t lo hi dst _ hve.1
        · intro j hj; rw [hm]
        · intro j hj hj'; rw [hm]
      · rw [hm]; exact hve.2
    refine ⟨t,86,Runs.seq hchoose ht,by decide,by simpa [size] using htr,?_,?_,hb.trans hvb⟩
    · intro r hr
      cases hr
      exact hEdge
    · intro a ha
      rw [hm,hvf a (by simpa [size] using ha)]
      rfl

#print axioms body_runs
end AssemblyP1.CleanRAMGraphCompactStep
