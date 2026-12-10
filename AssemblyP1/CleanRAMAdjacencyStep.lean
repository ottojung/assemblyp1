import AssemblyP1.CleanRAMAdjacencyPush

/-! Read an endpoint from the actual indexed arc and update its
adjacency row. The direction is fixed in the code (offset 5 or 6).
Register 22 is the one-based edge index. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMAdjacencyStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMAdjacencyRows CleanRAMAdjacencyPush CleanSuffixBatch CleanRAMPlacement
open CleanRAMCopy (Outside)
variable {w E : ℕ}

structure Ready (s : State w) (src base i left : ℕ) : Prop where
  source : regVal s 24=src
  baseReg : regVal s 20=base
  index : regVal s 22=i+1
  count : regVal s 27=left

def readSetup (off : ℕ) : List Arith := [.imm 5 off,.bin .add 5 24 5]
def readCode (off : ℕ) : Code :=
  .seq (block ((readSetup off).map Arith.instr)) (.prim (.load 5 5))
def advance : List Arith :=
  [.imm 8 7,.bin .add 24 24 8,.imm 8 1,.bin .add 22 22 8,.bin .sub 27 27 8]
def body (off : ℕ) : Code :=
  .seq (readCode off) (.seq CleanRAMAdjacencyPush.code (block (advance.map Arith.instr)))

theorem read_preserves (off : ℕ) (r : Reg) (hr : r≠5) :
    preserves r (readCode off) := by
  simp [readCode,readSetup,block,preserves,preservesInstr,Arith.instr,hr]

theorem read_runs (s : State w) (src off v : ℕ)
    (h24 : regVal s 24=src) (hoff : off<7) (hf : src+7<2^w)
    (hv : v<2^w) (hm : s.mem (encode w (src+off))=encode w v) :
    ∃ t,Runs (readCode off) s t 7 ∧ regVal t 5=v ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w (readSetup off) (regVal s) := by
    simp [readSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h24,
      show off<2^w by omega,show src+off<2^w by omega]
  obtain ⟨u,hu,hureg,hum,hub⟩ := block_refines (readSetup off) s hs
  have hu5 : regVal u 5=src+off := by
    rw [hureg]; simp [readSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h24]
  let t := (Instr.load 5 5).exec u
  have ht5 : regVal t 5=v := by
    change (u.mem (u.get 5)).val=_
    rw [get_of_regVal u 5 _ hu5 (by omega),hum,hm,encode_exact _ _ hv]
  exact ⟨t,Runs.seq hu (Runs.prim _ _),ht5,hum,hub⟩

theorem advance_runs (s : State w) (src base i left : ℕ)
    (hr : Ready s src base i (left+1)) (hf : src+7<2^w) (hi : i+2<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 11 ∧ Ready t (src+7) base (i+1) left ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 27).isLt
    change regVal s 27<2^w at h
    rw [hr.count] at h; omega
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.source,hr.index,hr.count,
      hf,hi,hl,show 7<2^w by omega,show 1<2^w by omega]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advance s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.source,hr.baseReg,hr.index,hr.count]

theorem body_runs (s : State w) (src base off left : ℕ)
    (a : Array (List (Fin E))) (f : Fin E → ℕ) (e : Fin E)
    (hr : Ready s src base e.val (left+1))
    (hm : s.mem (encode w (src+off))=encode w (f e))
    (he : f e< a.size) (hoff : off<7) (hsrc : src+7≤ base)
    (hf : base+5*a.size<2^w) (hi : e.val+2<2^w)
    (ha : RowsAt s base a) (hsize : ∀ i (hi : i< a.size),a[i].length ≤ 4)
    (hsmall : a[f e].length < 4) :
    ∃ t,Runs (body off) s t 43 ∧ Ready t (src+7) base (e.val+1) left ∧
      RowsAt t base (insertBucket f a e) ∧
      (∀ p,Outside p (base+5*f e) 5 → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu5,hum,hub⟩ := read_runs s src off (f e) hr.source hoff (by omega) (by omega) hm
  have hureg (r : Reg) (h : r≠5) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (read_preserves off r h))
  have hua : RowsAt u base a := by
    intro i h
    apply row_frame s u _ _ (ha i h) (hsize i h)
    intro j hj
    rw [hum]
  obtain ⟨v,hv,hvr,hvf,hvb⟩ := push_runs u base (f e) a[f e] e
    ((hureg 20 (by decide)).trans hr.baseReg) hu5 ((hureg 22 (by decide)).trans hr.index)
    (hua _ he) hsmall (by omega)
  have hvreg (r : Reg) (h : r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠8 ∧ r≠9) : regVal v r=regVal s r :=
    (congrArg Fin.val (run_frame hv (push_preserves r h.2))).trans (hureg r h.1)
  have hready : Ready v src base e.val (left+1) :=
    ⟨(hvreg 24 (by decide)).trans hr.source,(hvreg 20 (by decide)).trans hr.baseReg,
      (hvreg 22 (by decide)).trans hr.index,(hvreg 27 (by decide)).trans hr.count⟩
  have hva := rows_push u v base a f e he hua hsize hf hvr hvf
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs v src base e.val left hready (by omega) hi
  have hta : RowsAt t base (insertBucket f a e) := by
    intro i h
    unfold RowAt at *
    rw [htm]
    exact hva i h
  exact ⟨t,Runs.seq hu (Runs.seq hv ht),htr,hta,
    fun p hp=>by rw [htm,hvf p hp,hum],htb.trans (hvb.trans hub)⟩

#print axioms body_runs
end AssemblyP1.CleanRAMAdjacencyStep
