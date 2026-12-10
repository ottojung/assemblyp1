import AssemblyP1.CleanRAMArcEndpoint

/-! Store the complete graph arc as seven words: original read pointer,
three histogram counts, original dictionary ID, tail ID, head ID. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMArcStore
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphCompactEmit (EdgeAt)
open CleanRAMGraphCells CleanRAMSpill CleanRAMPlacement
open CleanObservedGraph CleanFixedTrie ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def ArcAt (s : State w) (lo hi dst : ℕ) (e : Arc L K) : Prop :=
  EdgeAt s lo hi dst (e.word,e.entry) ∧
  s.mem (encode w (dst+5))=encode w e.tail.val ∧
  s.mem (encode w (dst+6))=encode w e.head.val

def copySetup : List Instr := [.mov 0 25,.mov 1 24,.imm 2 5,.imm 4 1]
def storeSetup : List Arith := [.imm 31 5,.bin .add 31 24 31]
def code : Code := .seq (block copySetup)
  (.seq CleanRAMCopy.code (.seq (block (storeSetup.map Arith.instr)) (saveCode 0 [28,29])))

theorem copy_setup_preserves (r : Reg) (hr : 5≤r.val) : preserves r (block copySetup) := by
  have hn (q : Reg) (hq : q.val< 5) : r≠q := by intro he; rw [he] at hr; omega
  simp [copySetup,block,preserves,preservesInstr,hn 0 (by decide),hn 1 (by decide),
    hn 2 (by decide),hn 4 (by decide)]

theorem store_preserves (r : Reg) (hr : 5≤r.val) (h30 : r≠30) (h31 : r≠31) :
    preserves r code := by
  exact ⟨copy_setup_preserves r hr,CleanRAMGraphCompactEmit.copy_preserves r hr,
    by simp [storeSetup,block,preserves,preservesInstr,Arith.instr,h31],
    by simp [saveCode,saveCell,addr,block,preserves,preservesInstr,h30]⟩

theorem store_runs (s : State w) (lo hi src dst : ℕ) (e : Arc L K)
    (hsrc : EdgeAt s lo hi src (e.word,e.entry))
    (h25 : regVal s 25=src) (h24 : regVal s 24=dst)
    (h28 : regVal s 28=e.tail.val) (h29 : regVal s 29=e.head.val)
    (hsep : src+5≤ dst) (hhi : hi≤ dst) (hf : dst+7<2^w) :
    ∃ t,Runs code s t 95 ∧ ArcAt t lo hi dst e ∧
      (∀ a,Outside a dst 7 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let u := execBlock copySetup s
  have hu : Runs (block copySetup) s u 9 := block_runs _ _
  have hur : CleanRAMCopy.Ready u src dst 5 :=
    ⟨h25,h24,encode_exact _ _ (by omega),encode_exact _ _ (by omega)⟩
  obtain ⟨v,hv,hvr,hcopy,hvf,hvb⟩ :=
    CleanRAMCopy.loop_runs u src dst 5 hur (by omega) (by omega) (by omega)
  have hvreg (r : Reg) (hh : 5≤r.val) : regVal v r=regVal s r :=
    (congrArg Fin.val (run_frame hv (CleanRAMGraphCompactEmit.copy_preserves r hh))).trans
      (congrArg Fin.val (run_frame hu (copy_setup_preserves r hh)))
  have hv24 : regVal v 24=dst := (hvreg 24 (by decide)).trans h24
  have hs : Safe w storeSetup (regVal v) := by
    simp [storeSetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hv24,
      show 5<2^w by omega,show dst+5<2^w by omega]
  obtain ⟨z,hz,hzreg,hzm,hzb⟩ := block_refines storeSetup v hs
  have hz31 : regVal z 31=dst+5 := by rw [hzreg]; simp [storeSetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv24]
  have hz28 : regVal z 28=e.tail.val := by
    rw [hzreg]; simpa [storeSetup,calculate,Arith.update,Arith.dst] using (hvreg 28 (by decide)).trans h28
  have hz29 : regVal z 29=e.head.val := by
    rw [hzreg]; simpa [storeSetup,calculate,Arith.update,Arith.dst] using (hvreg 29 (by decide)).trans h29
  obtain ⟨t,ht,htcells,htf,htb,_⟩ := save_runs z (dst+5) 0 [28,29] hz31 (by simp; omega) (by decide)
  have hframe (a : Word w) (ha : Outside a dst 7) : t.mem a=s.mem a := by
    rw [htf a (by simp; unfold Outside at ha; omega),hzm]
    exact hvf a (by unfold Outside at *; omega)
  have hcopied (j : ℕ) (hj : j<5) : t.mem (encode w (dst+j))=s.mem (encode w (src+j)) := by
    rw [htf _ (by left; simp only [Nat.add_zero]; rw [encode_exact _ _ (by omega)]; omega),hzm,hcopy j hj]
    rfl
  obtain ⟨ptr,hlo,hptrhi,hp,h1,h2,h3,hread⟩ := hsrc.1
  have hed : EdgeAt t lo hi dst (e.word,e.entry) := by
    refine ⟨⟨ptr,hlo,hptrhi,?_,?_,?_,?_,?_⟩,?_⟩
    · simpa using (hcopied 0 (by decide)).trans hp
    · exact (hcopied 1 (by decide)).trans h1
    · exact (hcopied 2 (by decide)).trans h2
    · exact (hcopied 3 (by decide)).trans h3
    · intro i
      rw [hframe _ (by left; rw [encode_exact _ _ (by have := i.isLt; omega)]; have := i.isLt; omega)]
      exact hread i
    · exact (hcopied 4 (by decide)).trans hsrc.2
  have htail : t.mem (encode w (dst+5))=encode w e.tail.val := by
    have hh := htcells ⟨0,by decide⟩
    change t.mem (encode w (dst+5))=z.get 28 at hh
    exact hh.trans (get_of_regVal z 28 _ hz28 (hz28 ▸ (z.get 28).isLt))
  have hhead : t.mem (encode w (dst+6))=encode w e.head.val := by
    have hh := htcells ⟨1,by decide⟩
    change t.mem (encode w (dst+5+1))=z.get 29 at hh
    exact hh.trans (get_of_regVal z 29 _ hz29 (hz29 ▸ (z.get 29).isLt))
  exact ⟨t,Runs.seq hu (Runs.seq hv (Runs.seq hz ht)),⟨hed,htail,hhead⟩,hframe,htb.trans (hzb.trans hvb)⟩

#print axioms store_runs
end AssemblyP1.CleanRAMArcStore
