import AssemblyP1.CleanRAMACRowComplete

/-! Fixed RAM construction of the whole AC table from the flattened
trie. Both pointers advance by constant strides; each iteration writes
one complete row and preserves the raw input and all preceding rows. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMACTable
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement CleanACBuild
open CleanRAMACRowRead CleanRAMACRowComplete CleanRAMACRow
open CleanRAMACFail (HeaderAt)
open CleanRAMACTransition (ChildAt)

def RawAt {w : ℕ} (s : State w) (raw N : ℕ) (nodes : ℕ → Node) : Prop :=
  ∀ i,i<N → HeaderAt s (raw+6*i) (nodes i) ∧ ChildAt s (raw+6*i) (nodes i)

def TableFrame {w : ℕ} (s t : State w) (lo hi : ℕ) : Prop :=
  ∀ x : Word w,x.val<lo ∨ hi≤x.val → t.mem x=s.mem x

structure LoopReady {w : ℕ} (s : State w) (raw base i left : ℕ) : Prop where
  rawReg : regVal s 0=raw+6*i
  baseReg : regVal s 1=base
  indexReg : regVal s 2=i
  outReg : regVal s 3=base+5*i
  stride : regVal s 8=5
  count : regVal s 14=left
  one : regVal s 15=1
  rawStride : regVal s 16=6

def advance : List Arith :=
  [.bin .add 0 0 16,.bin .add 2 2 15,.bin .add 3 3 8,.bin .sub 14 14 15]
def body : Code := .seq CleanRAMACRow.code (block (advance.map Arith.instr))
def loopCode : Code := .loop 14 body
def init : List Instr :=
  [.imm 2 0,.mov 3 1,.imm 8 5,.imm 15 1,.imm 16 6]
def code : Code := .seq (block init) loopCode

theorem raw_frame {w : ℕ} {s t : State w} {raw N lo hi : ℕ} {nodes : ℕ → Node}
    (h : RawAt s raw N nodes) (hf : TableFrame s t lo hi)
    (hspace : raw+6*N<2^w) (hd : raw+6*N≤lo ∨ hi≤raw) :
    RawAt t raw N nodes := by
  intro i hi'
  obtain ⟨hh,hc⟩ := h i hi'
  have haddr (off : ℕ) (hoff : off<6) :
      t.mem (encode w (raw+6*i+off))=s.mem (encode w (raw+6*i+off)) := by
    apply hf
    rw [encode_exact _ _ (by omega)]
    omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa using (haddr 0 (by decide)).trans hh.1
  · exact (haddr 1 (by decide)).trans hh.2
  · intro a
    have ha := a.isLt
    rw [Nat.add_assoc,haddr (2+a.val) (by omega)]
    simpa [Nat.add_assoc] using hc a

theorem advance_runs {w : ℕ} (s : State w) (raw base i left : ℕ)
    (hr : LoopReady s raw base i (left+1))
    (hraw : raw+6*(i+1)<2^w) (hbase : base+5*(i+1)<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 9 ∧
      LoopReady t raw base (i+1) left ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have ha : raw+6*i+6<2^w := by omega
  have hb : i+1<2^w := by omega
  have hc : base+5*i+5<2^w := by omega
  have hl : left<2^w := by
    have hh : regVal s 14<2^w := (s.get 14).isLt
    rw [hr.count] at hh
    omega
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.rawReg,
      hr.indexReg,hr.outReg,hr.stride,hr.count,hr.one,hr.rawStride,ha,hb,hc,hl]
  obtain ⟨t,ht,hv,hm,hbits⟩ := block_refines advance s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,hm,hbits⟩ <;> rw [hv] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.rawReg,hr.baseReg,
      hr.indexReg,hr.outReg,hr.stride,hr.count,hr.one,hr.rawStride,Nat.mul_succ,Nat.add_assoc]

theorem body_runs {w N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (s : State w) (raw base i left : ℕ) (hi : i<N)
    (hr : LoopReady s raw base i (left+1))
    (hflat : RawAt s raw N nodes) (hp : PrefixAt s base (buildRows nodes i))
    (hraw : raw+6*N<2^w) (hbase : base+5*N<2^w)
    (hd : raw+6*N≤base ∨ base+5*N≤raw) :
    ∃ t k,Runs body s t k ∧ k≤175 ∧
      LoopReady t raw base (i+1) left ∧ RawAt t raw N nodes ∧
      PrefixAt t base (buildRows nodes (i+1)) ∧
      TableFrame s t (base+5*i) (base+5*(i+1)) ∧ t.bits=s.bits := by
  obtain ⟨hh,hc⟩ := hflat i hi
  obtain ⟨u,k,hu,hk,hup,huf,hub⟩ :=
    row_runs hT s (raw+6*i) base i hi hp hh hc hbase (by omega) (by omega)
      (by omega) hr.rawReg hr.baseReg hr.indexReg hr.outReg hr.stride
  have hreg (r : Reg) (hm : r∈[(0 : Reg),1,2,3,8,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]) :
      regVal u r=regVal s r := congrArg Fin.val (run_frame hu (row_preserves r hm))
  have hur : LoopReady u raw base i (left+1) :=
    ⟨(hreg 0 (by decide)).trans hr.rawReg,(hreg 1 (by decide)).trans hr.baseReg,
      (hreg 2 (by decide)).trans hr.indexReg,(hreg 3 (by decide)).trans hr.outReg,
      (hreg 8 (by decide)).trans hr.stride,(hreg 14 (by decide)).trans hr.count,
      (hreg 15 (by decide)).trans hr.one,(hreg 16 (by decide)).trans hr.rawStride⟩
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs u raw base i left hur (by omega) (by omega)
  have hf : TableFrame s t (base+5*i) (base+5*(i+1)) := by
    intro x hx
    exact (congrFun htm x).trans (huf x (by omega))
  have hp' : PrefixAt t base (buildRows nodes (i+1)) := by
    intro j off
    rw [htm]
    exact hup j off
  exact ⟨t,1+k+9,Runs.seq hu ht,by omega,htr,raw_frame hflat hf hraw (by omega),hp',hf,htb.trans hub⟩

theorem loop_runs {w N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (s : State w) (raw base i left : ℕ) (hN : i+left=N)
    (hr : LoopReady s raw base i left)
    (hflat : RawAt s raw N nodes) (hp : PrefixAt s base (buildRows nodes i))
    (hraw : raw+6*N<2^w) (hbase : base+5*N<2^w)
    (hd : raw+6*N≤base ∨ base+5*N≤raw) :
    ∃ t k,Runs loopCode s t k ∧ k≤176*left+1 ∧
      LoopReady t raw base N 0 ∧ RawAt t raw N nodes ∧
      PrefixAt t base (buildRows nodes N) ∧
      TableFrame s t (base+5*i) (base+5*N) ∧ t.bits=s.bits := by
  induction left generalizing s i with
  | zero =>
    have he : i=N := by omega
    subst i
    exact ⟨s,1,Runs.done hr.count,by decide,hr,hflat,hp,fun _ _=>rfl,rfl⟩
  | succ left ih =>
    have hi : i<N := by omega
    obtain ⟨u,j,hu,hj,hur,huf,hup,hux,hub⟩ :=
      body_runs hT s raw base i left hi hr hflat hp hraw hbase hd
    obtain ⟨t,k,ht,hk,htr,htf,htp,htx,htb⟩ :=
      ih u (i+1) (by omega) hur huf hup
    have hgo : (s.get 14).val≠0 := by change regVal s 14≠0; rw [hr.count]; omega
    exact ⟨t,1+j+k,Runs.more hgo hu ht,by omega,htr,htf,htp,
      fun x hx=>(htx x (by omega)).trans (hux x (by omega)),htb.trans hub⟩

theorem init_runs {w : ℕ} (s : State w) (raw base N : ℕ)
    (h0 : regVal s 0=raw) (h1 : regVal s 1=base) (h14 : regVal s 14=N)
    (hw : 6<2^w) :
    ∃ t,Runs (block init) s t 11 ∧
      LoopReady t raw base 0 N ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let t := execBlock init s
  have ht : Runs (block init) s t 11 := block_runs _ _
  have hreg (r : Reg) (hr : r=0 ∨ r=1 ∨ r=14) : regVal t r=regVal s r := by
    apply congrArg Fin.val (run_frame ht _)
    rcases hr with rfl|rfl|rfl <;> simp [init,block,preserves,preservesInstr]
  refine ⟨t,ht,⟨?_,(hreg 1 (by simp)).trans h1,?_,?_,?_,
    (hreg 14 (by simp)).trans h14,?_,?_⟩,rfl,rfl⟩
  · simpa using (hreg 0 (by simp)).trans h0
  · simp [t,init,execBlock,Instr.exec,at_put_other,encode_exact _ _ (by omega : 0<2^w)]
  · simpa [t,init,execBlock,Instr.exec,at_put_other,regVal,State.get,State.put,Function.update] using h1
  · simp [t,init,execBlock,Instr.exec,at_put_other,encode_exact _ _ (by omega : 5<2^w)]
  · simp [t,init,execBlock,Instr.exec,at_put_other,encode_exact _ _ (by omega : 1<2^w)]
  · simp [t,init,execBlock,Instr.exec,encode_exact _ _ hw]

theorem table_runs {w N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (s : State w) (raw base : ℕ)
    (hflat : RawAt s raw N nodes)
    (hraw : raw+6*N<2^w) (hbase : base+5*N<2^w)
    (hd : raw+6*N≤base ∨ base+5*N≤raw)
    (h0 : regVal s 0=raw) (h1 : regVal s 1=base) (h14 : regVal s 14=N) :
    ∃ t k,Runs code s t k ∧ k≤176*N+13 ∧
      RawAt t raw N nodes ∧ PrefixAt t base (buildRows nodes N) ∧
      TableFrame s t base (base+5*N) ∧ t.bits=s.bits := by
  have hn := hT.root
  obtain ⟨u,hu,hur,hum,hub⟩ := init_runs s raw base N h0 h1 h14 (by omega)
  have hf : RawAt u raw N nodes := by
    intro i hi
    obtain ⟨hh,hc⟩ := hflat i hi
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [hum]; exact hh.1
    · rw [hum]; exact hh.2
    · intro a; rw [hum]; exact hc a
  have hp : PrefixAt u base (buildRows nodes 0) := by
    intro i _
    have h := i.isLt
    simp [buildRows] at h
  obtain ⟨t,k,ht,hk,htr,htf,htp,htx,htb⟩ :=
    loop_runs hT u raw base 0 N (by simp) hur hf hp hraw hbase hd
  exact ⟨t,1+11+k,Runs.seq hu ht,by omega,htf,htp,
    fun x hx=>(htx x (by simpa using hx)).trans (congrFun hum x),htb.trans hub⟩

#print axioms table_runs
end AssemblyP1.CleanRAMACTable

