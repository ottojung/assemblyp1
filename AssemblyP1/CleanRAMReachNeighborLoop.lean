import AssemblyP1.CleanRAMReachNeighborRead

/-! Push a row of neighbors in physical slot order. The result is
the reverse of that slot order on the work stack, exactly as required
by the source list prepend. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMReachNeighborLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMReachStack CleanRAMReachNeighborRead
open CleanRAMCopy (Outside)
variable {w K E : ℕ}

structure Ready (s : State w) (arc stack ptr left count : ℕ) : Prop where
  arcReg : regVal s 16=arc
  stackReg : regVal s 18=stack
  ptrReg : regVal s 25=ptr
  leftReg : regVal s 26=left
  countReg : regVal s 19=count

def advance : List Arith := [.imm 6 1,.bin .add 25 25 6,.bin .sub 26 26 6]
def body (off : ℕ) : Code := .seq (CleanRAMReachNeighborRead.code off)
  (.seq pushCode (block (advance.map Arith.instr)))
def code (off : ℕ) : Code := .loop 26 (body off)

theorem advance_runs (s : State w) (arc stack ptr left count : ℕ)
    (h : Ready s arc stack ptr (left+1) count) (hp : ptr+1<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 7 ∧
      Ready t arc stack (ptr+1) left count ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have hh := (s.get 26).isLt
    change regVal s 26<2^w at hh
    rw [h.leftReg] at hh
    omega
  have hs : Safe w advance (regVal s) := by
    simp [CleanRAMReachNeighborLoop.advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,h.ptrReg,h.leftReg,hp,hl,
      show 1<2^w by omega]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advance s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      h.arcReg,h.stackReg,h.ptrReg,h.leftReg,h.countReg]

theorem body_runs (s : State w) (arc stack ptr off left : ℕ) (todo : List (Fin K))
    (e : Fin E) (f : Fin E → Fin K)
    (hr : Ready s arc stack ptr (left+1) todo.length)
    (hs : StackAt s stack todo) (he : s.mem (encode w ptr)=encode w (e.val+1))
    (hends : EndpointsAt s arc off f)
    (hoff : off<7) (ha : arc+7*E+1<2^w) (hK : K< 2^w)
    (hp : ptr+1<2^w) (hf : stack+todo.length+1<2^w) :
    ∃ t,Runs (body off) s t 37 ∧ Ready t arc stack (ptr+1) left (todo.length+1) ∧
      StackAt t stack (f e::todo) ∧
      (∀ a,Outside a (stack+todo.length) 1 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu2,hum,hub⟩ := CleanRAMReachNeighborRead.read_runs s arc ptr off f e
    hr.arcReg hr.ptrReg he hends hoff ha hK
  have hreg (r : Reg) (h : r≠2 ∧ r≠5 ∧ r≠6) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (preserves_read off r h))
  have hus : StackAt u stack todo := by
    intro j hj
    rw [hum]
    exact hs j hj
  obtain ⟨v,hv,hv19,hvs,hvf,hvb⟩ := push_runs u stack todo (f e)
    ((hreg 18 (by decide)).trans hr.stackReg) ((hreg 19 (by decide)).trans hr.countReg) hu2 hus hf
  have hvreg (r : Reg) (h : r≠2 ∧ r≠5 ∧ r≠6 ∧ r≠19) : regVal v r=regVal s r :=
    (congrArg Fin.val (run_frame hv (push_preserves r ⟨h.2.1,h.2.2.1,h.2.2.2⟩))).trans
      (hreg r ⟨h.1,h.2.1,h.2.2.1⟩)
  have hvr : Ready v arc stack ptr (left+1) (todo.length+1) :=
    ⟨(hvreg 16 (by decide)).trans hr.arcReg,(hvreg 18 (by decide)).trans hr.stackReg,
      (hvreg 25 (by decide)).trans hr.ptrReg,(hvreg 26 (by decide)).trans hr.leftReg,hv19⟩
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs v arc stack ptr left (todo.length+1) hvr hp
  refine ⟨t,Runs.seq hu (Runs.seq hv ht),htr,?_,?_,htb.trans (hvb.trans hub)⟩
  · intro j hj
    rw [htm]
    exact hvs j hj
  · intro p hp'
    rw [htm,hvf p hp',hum]

set_option maxHeartbeats 1000000 in
theorem loop_runs (s : State w) (arc stack ptr off : ℕ) (xs : List (Fin E))
    (todo : List (Fin K)) (f : Fin E → Fin K)
    (hr : Ready s arc stack ptr xs.length todo.length)
    (hs : StackAt s stack todo) (hslots : SlotsAt s ptr xs) (hends : EndpointsAt s arc off f)
    (hoff : off<7) (ha : arc+7*E+1≤ stack) (hp : ptr+xs.length≤ stack)
    (hK : K< 2^w) (hf : stack+todo.length+xs.length+1<2^w) :
    ∃ t k,Runs (code off) s t k ∧ k≤38*xs.length+1 ∧
      Ready t arc stack (ptr+xs.length) 0 (todo.length+xs.length) ∧
      StackAt t stack ((xs.map f).reverse++todo) ∧
      (∀ a,Outside a (stack+todo.length) xs.length → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  induction xs generalizing s ptr todo with
  | nil => exact ⟨s,1,Runs.done hr.leftReg,by simp,by simpa using hr,
      by simpa using hs,fun _ _=>rfl,rfl⟩
  | cons e es ih =>
    simp only [List.length_cons] at hp hf
    obtain ⟨u,hu,hur,hus,huf,hub⟩ := body_runs s arc stack ptr off es.length todo e f
      hr hs hslots.1 hends hoff (by omega) hK (by omega) (by omega)
    have hue : EndpointsAt u arc off f := by
      intro i
      rw [huf _ (by left; rw [encode_exact _ _ (by have := i.isLt; omega)]; have := i.isLt; omega)]
      exact hends i
    have hslots' : SlotsAt u (ptr+1) es := by
      apply slots_frame s u (ptr+1) es hslots.2
      intro j hj
      apply huf
      left
      rw [encode_exact _ _ (by omega)]
      omega
    obtain ⟨t,k,ht,hk,htr,hts,htf,htb⟩ := ih u (ptr+1) (f e::todo) hur hus hslots' hue
      (by omega) (by simpa only [List.length_cons] using (show stack+(todo.length+1)+es.length+1<2^w by omega))
    have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.leftReg]; simp
    refine ⟨t,1+37+k,Runs.more hg hu ht,?_,?_,?_,?_,htb.trans hub⟩
    · simp only [List.length_cons]; omega
    · constructor
      · exact htr.arcReg
      · exact htr.stackReg
      · rw [htr.ptrReg]; simp only [List.length_cons]; omega
      · exact htr.leftReg
      · rw [htr.countReg]; simp only [List.length_cons]; omega
    · simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using hts
    · intro p hp'
      simp only [List.length_cons] at hp'
      rw [htf _ (by unfold Outside at *; simp only [List.length_cons]; omega),huf _ (by unfold Outside at *; omega)]

theorem code_preserves (off : ℕ) (r : Reg)
    (h : r≠2 ∧ r≠5 ∧ r≠6 ∧ r≠19 ∧ r≠25 ∧ r≠26) :
    preserves r (code off) := by
  change preserves r (CleanRAMReachNeighborRead.code off) ∧
    preserves r pushCode ∧ preserves r (block (advance.map Arith.instr))
  exact ⟨preserves_read off r ⟨h.1,h.2.1,h.2.2.1⟩,
    push_preserves r ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩,
    by simp [advance,block,preserves,preservesInstr,Arith.instr,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]⟩

#print axioms loop_runs
end AssemblyP1.CleanRAMReachNeighborLoop
