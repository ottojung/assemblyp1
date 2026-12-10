import AssemblyP1.CleanRAMFlattenLoop

/-! Root enqueue and exact initial FIFO registers. The code does not
receive a node count; it starts with a single pending root. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFlattenInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanFixedTrie CleanTrieFlatten CleanTrieFIFO
open CleanRAMFlattenLayout CleanRAMFlattenBody

abbrev Mem (w : ℕ) := Word w → Word w

structure Start {w : ℕ} (s : State w) (l : Layout w) (p : ℕ) : Prop where
  queue : regVal s 17=l.queue
  raw : regVal s 19=l.raw
  root : regVal s 24=p
  term : regVal s 29=l.term

def constants : List Instr :=
  [.imm 25 0,.imm 27 1,.imm 28 6,.imm 22 1,.imm 30 1]
def stores : List Instr :=
  [.store 17 24,.store 19 25,.bin .add 6 19 27,.store 6 25]
def tails : List Arith := [.bin .add 20 17 27,.bin .add 21 19 28]
def initCode : Code := .seq (block constants)
  (.seq (block stores) (block (tails.map Arith.instr)))
def code : Code := .seq initCode CleanRAMFlattenLoop.code

theorem init_runs {w : ℕ} (s : State w) (l : Layout w) (p : ℕ) (r : Trie Entry)
    (hr : Start s l p) (hc : 1<l.cap)
    (hj : SourceJob s.mem l p ⟨r,0,0⟩) :
    ∃ t,Runs initCode s t 27 ∧ Ready t l 0 1 ∧
      SourceAt t s.mem l ∧ JobsAt t s.mem l 0 [⟨r,0,0⟩] ∧
      GlobalFrame s t l ∧ t.bits=s.bits := by
  have hq := l.rawOrder
  have hraw := l.termOrder
  have hw := l.fits
  have hsrc := l.queueOrder
  have hp := source_job_region hj
  let u := execBlock constants s
  have hu : Runs (block constants) s u 11 := block_runs _ _
  have hu17 : regVal u 17=l.queue := by simpa [u,constants,execBlock,Instr.exec,at_put_other] using hr.queue
  have hu19 : regVal u 19=l.raw := by simpa [u,constants,execBlock,Instr.exec,at_put_other] using hr.raw
  have hu24 : regVal u 24=p := by simpa [u,constants,execBlock,Instr.exec,at_put_other] using hr.root
  have hu29 : regVal u 29=l.term := by simpa [u,constants,execBlock,Instr.exec,at_put_other] using hr.term
  have hu25 : regVal u 25=0 := by simp [u,constants,execBlock,Instr.exec,at_put_other,encode_exact _ _ (by omega : 0<2^w)]
  have hu27 : regVal u 27=1 := by simp [u,constants,execBlock,Instr.exec,at_put_other,encode_exact _ _ (by omega : 1<2^w)]
  have hu28 : regVal u 28=6 := by simp [u,constants,execBlock,Instr.exec,at_put_other,encode_exact _ _ (by omega : 6<2^w)]
  have hu22 : regVal u 22=1 := by simp [u,constants,execBlock,Instr.exec,at_put_other,encode_exact _ _ (by omega : 1<2^w)]
  have hu30 : regVal u 30=1 := by simp [u,constants,execBlock,Instr.exec,encode_exact _ _ (by omega : 1<2^w)]
  have hu17' := get_of_regVal u 17 _ hu17 (by omega)
  have hu19' := get_of_regVal u 19 _ hu19 (by omega)
  have hu24' := get_of_regVal u 24 _ hu24 (by omega)
  have hu25' := get_of_regVal u 25 _ hu25 (by omega)
  let a := (Instr.store 17 24).exec u
  let b := (Instr.store 19 25).exec a
  have ham : a.mem=Function.update s.mem (encode w l.queue) (encode w p) := by
    change Function.update s.mem (u.get 17) (u.get 24)=_
    rw [hu17',hu24']
  have hbm : b.mem=Function.update a.mem (encode w l.raw) (encode w 0) := by
    change Function.update a.mem (u.get 19) (u.get 25)=_
    rw [hu19',hu25']
  let c := (Instr.bin .add 6 19 27).exec b
  have hc6 : regVal c 6=l.raw+1 := by
    change (CleanRAMArithmetic.add (u.get 19) (u.get 27)).val=_
    rw [add_exact _ _ (by change regVal u 19+regVal u 27<2^w; omega)]
    exact congrArg₂ (·+·) hu19 hu27
  let v := (Instr.store 6 25).exec c
  have hvm : v.mem=Function.update b.mem (encode w (l.raw+1)) (encode w 0) := by
    change Function.update b.mem (c.get 6) (c.get 25)=_
    rw [get_of_regVal c 6 _ hc6 (by omega),show c.get 25=u.get 25 by
      simp [c,Instr.exec,get_put_other]; rfl,hu25']
  have hv : Runs (block stores) u v 9 := block_runs _ _
  have hreg (r : Reg) (hr : r≠6) : regVal v r=regVal u r :=
    congrArg Fin.val (run_frame hv (by simp [stores,block,preserves,preservesInstr,hr]))
  have hv17 := (hreg 17 (by decide)).trans hu17
  have hv19 := (hreg 19 (by decide)).trans hu19
  have hv27 := (hreg 27 (by decide)).trans hu27
  have hv28 := (hreg 28 (by decide)).trans hu28
  have hq1 : l.queue+1<2^w := by omega
  have hr6 : l.raw+6<2^w := by omega
  have hs : Safe w tails (regVal v) := by
    simp [tails,Safe,Arith.result,Arith.update,Arith.dst,natEval,hv17,hv19,hv27,hv28,hq1,hr6]
  obtain ⟨t,ht,htv,htm,htb⟩ := block_refines tails v hs
  have hmem : t.mem=Function.update (Function.update
      (Function.update s.mem (encode w l.queue) (encode w p))
      (encode w l.raw) (encode w 0)) (encode w (l.raw+1)) (encode w 0) := by
    rw [htm,hvm,hbm,ham]
  have hframe (x : Word w) (hx : x.val≠l.queue) (hy : x.val≠l.raw) (hz : x.val≠l.raw+1) :
      t.mem x=s.mem x := by
    have hne (y : ℕ) (hy : y<2^w) (hne : x.val≠y) : x≠encode w y := by
      intro he
      have hv := congrArg Fin.val he
      rw [encode_exact _ _ hy] at hv
      exact hne hv
    rw [hmem,Function.update_of_ne (hne _ (by omega) hz),
      Function.update_of_ne (hne _ (by omega) hy),Function.update_of_ne (hne _ (by omega) hx)]
  have hready : Ready t l 0 1 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [htv]
    · simpa [tails,calculate,Arith.update,Arith.dst] using hv17
    · simpa [tails,calculate,Arith.update,Arith.dst] using hv19
    · simp [tails,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv17,hv27]
    · simp [tails,calculate,Arith.result,Arith.update,Arith.dst,natEval,hv19,hv28]
    · simpa [tails,calculate,Arith.update,Arith.dst] using (hreg 22 (by decide)).trans hu22
    · simpa [tails,calculate,Arith.update,Arith.dst] using (hreg 25 (by decide)).trans hu25
    · simpa [tails,calculate,Arith.update,Arith.dst] using hv27
    · simpa [tails,calculate,Arith.update,Arith.dst] using hv28
    · simpa [tails,calculate,Arith.update,Arith.dst] using (hreg 29 (by decide)).trans hu29
    · simpa [tails,calculate,Arith.update,Arith.dst] using (hreg 30 (by decide)).trans hu30
  have he (x y : ℕ) (hx : x<2^w) (hy : y<2^w) (hne : x≠y) :
      encode w x≠encode w y := by
    intro h
    have hv := congrArg Fin.val h
    rw [encode_exact _ _ hx,encode_exact _ _ hy] at hv
    exact hne hv
  refine ⟨t,Runs.seq hu (Runs.seq hv ht),hready,?_,?_,?_,htb⟩
  · intro x hx hy
    exact hframe x (by omega) (by omega) (by omega)
  · intro k
    have hk : k.val=0 := by
      have h : k.val < 1 := k.isLt
      omega
    have hj' : JobAt t s.mem l 0 ⟨r,0,0⟩ := by
      refine ⟨p,hj,?_,?_,?_⟩
      · rw [hmem]
        simp [Function.update_of_ne,he _ _ (by omega) (by omega) (by omega : l.queue≠l.raw+1),
          he _ _ (by omega) (by omega) (by omega : l.queue≠l.raw)]
      · rw [hmem]
        simp [Function.update_of_ne,he _ _ (by omega) (by omega) (by omega : l.raw≠l.raw+1)]
      · rw [hmem]
        simp
    have hget : ([⟨r,0,0⟩] : List (Job Entry))[k]=⟨r,0,0⟩ := by simp
    rw [hget,hk]
    exact hj'
  · intro x hx
    exact hframe x (by omega) (by omega) (by omega)

theorem flatten_runs {w : ℕ} (s : State w) (l : Layout w) (p : ℕ) (r : Trie Entry)
    (hr : Start s l p) (hc : nodeCount r<l.cap)
    (hj : SourceJob s.mem l p ⟨r,0,0⟩) :
    ∃ t k,Runs code s t k ∧ k≤213*nodeCount r+29 ∧
      Ready t l (nodeCount r) 0 ∧ SourceAt t s.mem l ∧
      RowsAt t l 0 (flatten r) ∧ GlobalFrame s t l ∧ t.bits=s.bits := by
  have hnon : nonempty r := (CleanTrieContract.nonempty_iff r).mpr (by
    intro he
    have ht := hj.tree
    change CleanRAMTrieLookup.TreeAt s.mem p r at ht
    rw [he] at ht
    exact hj.nonnull ht)
  have hpos : 0<nodeCount r := hnon
  obtain ⟨u,hu,hur,hus,huj,huf,hub⟩ := init_runs s l p r hr (by omega) hj
  obtain ⟨t,k,ht,hk,htr,hts,htrows,_,htf,htb⟩ :=
    CleanRAMFlattenLoop.loop_runs u s.mem l 0 (nodeCount r) [⟨r,0,0⟩]
      hur hus huj (by simp) (by simpa using hc)
  rw [fifo_flatten r hnon] at htrows
  refine ⟨t,1+27+k,Runs.seq hu ht,?_,?_,hts,htrows,
    fun x hx=>(htf x hx).trans (huf x hx),htb.trans hub⟩
  · simp at hk
    omega
  · simpa using htr

#print axioms init_runs
#print axioms flatten_runs
end AssemblyP1.CleanRAMFlattenInit

