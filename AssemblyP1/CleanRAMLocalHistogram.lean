import AssemblyP1.CleanCandidateHistogram
import AssemblyP1.CleanRAMCopy
import AssemblyP1.CleanRAMRegisterFrame
import AssemblyP1.CleanRAMOutput
import AssemblyP1.CleanNearRuntime

/-! Fixed-memory update of one candidate-local histogram cell. Each input
item has five words (class ID and the four dictionary payload words).
Each output cell has five words (multiplicity and the same payload).
The existing source update replaces the payload and increments the
multiplicity. Every address calculation, load, increment and store is
charged, including the four payload copies. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLocalHistogram
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMPlacement
open CleanCandidateHistogram CleanFixedTrie
open CleanRAMCopy (Outside)

def payloadWord (p : Option Entry) (j : Fin 4) : ℕ :=
  match p with
  | none => 0
  | some e => if j.val=0 then e.id+1 else if j.val=1 then e.first
      else if j.val=2 then e.second else e.third

def PayloadAt {w : ℕ} (s : State w) (base : ℕ) (p : Option Entry) : Prop :=
  ∀ j : Fin 4, s.mem (encode w (base+j.val))=encode w (payloadWord p j)

def CellAt {w : ℕ} (s : State w) (base : ℕ) (c : Cell) : Prop :=
  s.mem (encode w base)=encode w c.count ∧ PayloadAt s (base+1) c.payload

def ItemAt {w : ℕ} (s : State w) (base : ℕ) (e : Item) : Prop :=
  s.mem (encode w base)=encode w e.1 ∧ PayloadAt s (base+1) e.2

def CellsAt {w : ℕ} (s : State w) (base : ℕ) (a : Array Cell) : Prop :=
  ∀ i, i<a.size → CellAt s (base+5*i) a[i]!

-- 10 item pointer, 11 cell base, 12 item count, 13 one, 14 five.
-- 15 class ID, 16 cell address, 17 multiplicity.
-- 0,1,2,4 are the fixed copy loop's registers.
def headInstrs : List Instr :=
  [.load 15 10,.bin .mul 16 15 14,.bin .add 16 11 16,
   .load 17 16,.bin .add 17 17 13,.store 16 17,
   .bin .add 0 10 13,.bin .add 1 16 13,.imm 2 4,.mov 4 13]
def advanceInstrs : List Instr := [.bin .add 10 10 14,.bin .sub 12 12 13]
def body : Code := .seq (block headInstrs)
  (.seq CleanRAMCopy.code (block advanceInstrs))
def code : Code := .loop 12 body

structure Ready {w : ℕ} (s : State w) (ptr base left : ℕ) : Prop where
  pointer : regVal s 10=ptr
  cells : regVal s 11=base
  remaining : regVal s 12=left
  one : regVal s 13=1
  five : regVal s 14=5

theorem head_runs {w : ℕ} (s : State w) (ptr base left : ℕ)
    (e : Item) (c : Cell)
    (hr : Ready s ptr base left)
    (hptr : ptr+5<2^w) (hcell : base+5*e.1+5<2^w)
    (hc : c.count+1<2^w)
    (he : ItemAt s ptr e) (hm : CellAt s (base+5*e.1) c) :
    ∃ u,Runs (block headInstrs) s u 21 ∧
      CleanRAMCopy.Ready u (ptr+1) (base+5*e.1+1) 4 ∧
      u.mem=Function.update s.mem (encode w (base+5*e.1)) (encode w (c.count+1)) ∧
      u.bits=s.bits ∧ Ready u ptr base left := by
  have hi : e.1<2^w := by omega
  have hptrWord := get_of_regVal s 10 ptr hr.pointer (by omega)
  let a := (Instr.load 15 10).exec s
  have ha15 : regVal a 15=e.1 := by
    change (s.mem (s.get 10)).val=_
    rw [hptrWord,he.1,encode_exact _ _ hi]
  have ha14 : regVal a 14=5 := by simpa [a,Instr.exec,at_put_other] using hr.five
  let b := (Instr.bin .mul 16 15 14).exec a
  have hb16 : regVal b 16=5*e.1 := by
    change (CleanRAMArithmetic.mul (a.get 15) (a.get 14)).val=_
    rw [mul_exact _ _ (by change regVal a 15*regVal a 14<2^w; rw [ha15,ha14]; omega)]
    change regVal a 15*regVal a 14=_
    rw [ha15,ha14]
    omega
  have hb11 : regVal b 11=base := by simpa [b,a,Instr.exec,at_put_other] using hr.cells
  let d := (Instr.bin .add 16 11 16).exec b
  have hd16 : regVal d 16=base+5*e.1 := by
    change (CleanRAMArithmetic.add (b.get 11) (b.get 16)).val=_
    rw [add_exact _ _ (by change regVal b 11+regVal b 16<2^w; rw [hb11,hb16]; omega)]
    change regVal b 11+regVal b 16=_
    rw [hb11,hb16]
  have hdAddr := get_of_regVal d 16 _ hd16 (by omega)
  let f := (Instr.load 17 16).exec d
  have hf17 : regVal f 17=c.count := by
    change (d.mem (d.get 16)).val=_
    rw [hdAddr,show d.mem=s.mem from rfl,hm.1,encode_exact _ _ (by omega)]
  have hf13 : regVal f 13=1 := by simpa [f,d,b,a,Instr.exec,at_put_other] using hr.one
  let g := (Instr.bin .add 17 17 13).exec f
  have hg17 : regVal g 17=c.count+1 := by
    change (CleanRAMArithmetic.add (f.get 17) (f.get 13)).val=_
    rw [add_exact _ _ (by change regVal f 17+regVal f 13<2^w; rw [hf17,hf13]; exact hc)]
    change regVal f 17+regVal f 13=_
    rw [hf17,hf13]
  have hg16 : regVal g 16=base+5*e.1 := by simpa [g,f,Instr.exec,at_put_other] using hd16
  let v := (Instr.store 16 17).exec g
  have hvMem : v.mem=Function.update s.mem (encode w (base+5*e.1)) (encode w (c.count+1)) := by
    change Function.update g.mem (g.get 16) (g.get 17)=_
    rw [get_of_regVal g 16 _ hg16 (by omega),get_of_regVal g 17 _ hg17 hc]
    rfl
  have hv10 : regVal v 10=ptr := by
    change regVal g 10=ptr
    simpa [g,f,d,b,a,Instr.exec,at_put_other] using hr.pointer
  have hv13 : regVal v 13=1 := by
    change regVal g 13=1
    simpa [g,Instr.exec,at_put_other] using hf13
  let q := (Instr.bin .add 0 10 13).exec v
  have hq0 : regVal q 0=ptr+1 := by
    change (CleanRAMArithmetic.add (v.get 10) (v.get 13)).val=_
    rw [add_exact _ _ (by change regVal v 10+regVal v 13<2^w; rw [hv10,hv13]; omega)]
    change regVal v 10+regVal v 13=_
    rw [hv10,hv13]
  have hq16 : regVal q 16=base+5*e.1 := by
    change regVal (v.put 0 (Bin.add.eval (v.get 10) (v.get 13))) 16=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact hg16
  have hq13 : regVal q 13=1 := by simpa [q,Instr.exec,at_put_other] using hv13
  let r := (Instr.bin .add 1 16 13).exec q
  have hr1 : regVal r 1=base+5*e.1+1 := by
    change (CleanRAMArithmetic.add (q.get 16) (q.get 13)).val=_
    rw [add_exact _ _ (by change regVal q 16+regVal q 13<2^w; rw [hq16,hq13]; omega)]
    change regVal q 16+regVal q 13=_
    rw [hq16,hq13]
  let u := execBlock [.imm 2 4,.mov 4 13] r
  have hu0 : regVal u 0=ptr+1 := by simpa [u,r,execBlock,Instr.exec,at_put_other] using hq0
  have hu1 : regVal u 1=base+5*e.1+1 := by simpa [u,execBlock,Instr.exec,at_put_other] using hr1
  have hu2 : regVal u 2=4 := by
    simp [u,execBlock,Instr.exec,at_put_other,encode_exact _ _ (show 4<2^w by omega)]
  have hu4 : regVal u 4=1 := by
    change regVal (r.put 2 (encode w 4)) 13=1
    rw [at_put_other _ _ _ _ (by decide)]
    simpa [r,Instr.exec,at_put_other] using hq13
  have hrun : Runs (block headInstrs) s u 21 := block_runs headInstrs s
  have hpres (r : Reg) (h : preserves r (block headInstrs)) :
      regVal u r=regVal s r := congrArg Fin.val (run_frame hrun h)
  refine ⟨u,hrun,⟨hu0,hu1,hu2,hu4⟩,hvMem,rfl,?_⟩
  exact ⟨(hpres 10 (by simp [preserves,preservesInstr,block,headInstrs])).trans hr.pointer,
    (hpres 11 (by simp [preserves,preservesInstr,block,headInstrs])).trans hr.cells,(hpres 12 (by simp [preserves,preservesInstr,block,headInstrs])).trans hr.remaining,
    (hpres 13 (by simp [preserves,preservesInstr,block,headInstrs])).trans hr.one,(hpres 14 (by simp [preserves,preservesInstr,block,headInstrs])).trans hr.five⟩

theorem advance_runs {w : ℕ} (s : State w) (ptr base left : ℕ)
    (hr : Ready s ptr base (left+1)) (hptr : ptr+5<2^w) :
    ∃ t,Runs (block advanceInstrs) s t 5 ∧ Ready t (ptr+5) base left ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.bin .add 10 10 14).exec s
  have hu10 : regVal u 10=ptr+5 := by
    change (CleanRAMArithmetic.add (s.get 10) (s.get 14)).val=_
    rw [add_exact _ _ (by change regVal s 10+regVal s 14<2^w; rw [hr.pointer,hr.five]; exact hptr)]
    change regVal s 10+regVal s 14=_
    rw [hr.pointer,hr.five]
  have hu12 : regVal u 12=left+1 := by simpa [u,Instr.exec,at_put_other] using hr.remaining
  have hu13 : regVal u 13=1 := by simpa [u,Instr.exec,at_put_other] using hr.one
  let t := (Instr.bin .sub 12 12 13).exec u
  have ht12 : regVal t 12=left := by
    change (CleanRAMArithmetic.sub (u.get 12) (u.get 13)).val=_
    rw [sub_exact]
    change regVal u 12-regVal u 13=_
    rw [hu12,hu13]
    omega
  refine ⟨t,block_runs advanceInstrs s,⟨?_,?_,ht12,?_,?_⟩,rfl,rfl⟩
  · simpa [t,Instr.exec,at_put_other] using hu10
  · simpa [t,u,Instr.exec,at_put_other] using hr.cells
  · simpa [t,Instr.exec,at_put_other] using hu13
  · simpa [t,u,Instr.exec,at_put_other] using hr.five


/-- One actual iteration: increment the indexed count and overwrite
its payload, exactly as the source array update. -/
theorem body_runs {w : ℕ} (s : State w) (ptr base left : ℕ)
    (e : Item) (a : Array Cell)
    (hr : Ready s ptr base (left+1))
    (hptr : ptr+5<2^w) (hbase : base+5*a.size<2^w)
    (hi : e.1<a.size) (hc : a[e.1]!.count+1<2^w)
    (hsep : ptr+5 ≤ base ∨ base+5*a.size ≤ ptr)
    (he : ItemAt s ptr e) (ha : CellsAt s base a) :
    ∃ t,Runs body s t 77 ∧ Ready t (ptr+5) base left ∧
      CellsAt t base (update a e) ∧
      (∀ b : Word w,Outside b (base+5*e.1) 5 → t.mem b=s.mem b) ∧
      t.bits=s.bits := by
  let row := base+5*e.1
  have hrow : row+5<2^w := by dsimp [row]; omega
  obtain ⟨u,hu,hur,hum,hub,huReady⟩ :=
    head_runs s ptr base (left+1) e a[e.1]! hr hptr hrow hc he (ha e.1 hi)
  obtain ⟨v,hv,_,hcopy,hvFrame,hvb⟩ :=
    CleanRAMCopy.loop_runs u (ptr+1) (row+1) 4 hur
      (by omega) (by omega) (by dsimp [row]; omega)
  have hvReg (r : Reg) (hp : preserves r CleanRAMCopy.code) :
      regVal v r=regVal u r := congrArg Fin.val (run_frame hv hp)
  have hvReady : Ready v ptr base (left+1) :=
    ⟨(hvReg 10 (by simp [preserves,preservesInstr,CleanRAMCopy.code,
          CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,block])).trans huReady.pointer,
     (hvReg 11 (by simp [preserves,preservesInstr,CleanRAMCopy.code,
          CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,block])).trans huReady.cells,
     (hvReg 12 (by simp [preserves,preservesInstr,CleanRAMCopy.code,
          CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,block])).trans huReady.remaining,
     (hvReg 13 (by simp [preserves,preservesInstr,CleanRAMCopy.code,
          CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,block])).trans huReady.one,
     (hvReg 14 (by simp [preserves,preservesInstr,CleanRAMCopy.code,
          CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,block])).trans huReady.five⟩
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs v ptr base left hvReady hptr
  have hframe (b : Word w) (hb : Outside b row 5) : t.mem b=s.mem b := by
    rw [htm,hvFrame _ (by unfold Outside at *; omega),hum,Function.update_of_ne]
    intro h
    have hval := congrArg Fin.val h
    rw [encode_exact _ _ (by omega : row<2^w)] at hval
    unfold Outside at hb
    omega
  have hnew : CellAt t row ⟨a[e.1]!.count+1,e.2⟩ := by
    constructor
    · rw [htm,hvFrame _ (by unfold Outside; rw [encode_exact _ _ (by omega : row<2^w)]; omega),
        hum,Function.update_self]
    · intro j
      have hj := j.isLt
      rw [htm,hcopy j.val hj,hum,Function.update_of_ne]
      · exact he.2 j
      · intro h
        have hval := congrArg Fin.val h
        rw [encode_exact _ _ (by omega : ptr+1+j.val<2^w),
          encode_exact _ _ (by omega : row<2^w)] at hval
        dsimp [row] at hval
        omega
  refine ⟨t,Runs.seq hu (Runs.seq hv ht),htr,?_,hframe,htb.trans (hvb.trans hub)⟩
  intro i hi'
  have hiA : i<a.size := by simpa using hi'
  rw [update_at a e i hiA]
  by_cases h : e.1=i
  · rw [ite_eq_left h,←h]
    exact hnew
  · rw [ite_eq_right h]
    obtain ⟨hcount,hpay⟩ := ha i hiA
    constructor
    · rw [hframe _ (by
          unfold Outside
          rw [encode_exact _ _ (by omega : base+5*i<2^w)]
          dsimp [row]
          omega)]
      exact hcount
    · intro j
      have hj := j.isLt
      rw [hframe _ (by
          unfold Outside
          rw [encode_exact _ _ (by omega : base+5*i+1+j.val<2^w)]
          dsimp [row]
          omega)]
      exact hpay j

def ItemsAt {w : ℕ} (s : State w) (ptr : ℕ) : List Item → Prop
  | [] => True
  | e::es => ItemAt s ptr e ∧ ItemsAt s (ptr+5) es

theorem items_frame {w : ℕ} (s t : State w) (ptr : ℕ) (xs : List Item)
    (h : ItemsAt s ptr xs)
    (hf : ∀ i<5*xs.length,t.mem (encode w (ptr+i))=s.mem (encode w (ptr+i))) :
    ItemsAt t ptr xs := by
  induction xs generalizing ptr with
  | nil => trivial
  | cons e es ih =>
    refine ⟨⟨?_,?_⟩,?_⟩
    · have h0 := hf 0 (by simp)
      simpa using h0.trans h.1.1
    · intro j
      have hj := j.isLt
      rw [show ptr+1+j.val=ptr+(1+j.val) by omega,hf _ (by simp; omega)]
      simpa [Nat.add_assoc] using h.1.2 j
    · apply ih (ptr+5) h.2
      intro i hi
      rw [show ptr+5+i=ptr+(5+i) by omega,hf _ (by simp; omega)]

def CountBound (a : Array Cell) (k : ℕ) : Prop :=
  ∀ i<a.size,a[i]!.count≤k

theorem update_bound (a : Array Cell) (e : Item) (k : ℕ)
    (h : CountBound a k) : CountBound (update a e) (k+1) := by
  intro i hi
  have hi' : i<a.size := by simpa using hi
  rw [update_at a e i hi']
  have hb := h i hi'
  by_cases he : e.1=i
  · rw [ite_eq_left he]
    exact Nat.add_le_add_right hb 1
  · rw [ite_eq_right he]
    exact Nat.le_succ_of_le hb

/-- Full fixed scan of already materialized class-ID / dictionary
payload records. The table is updated by the existing source fold.
A bound on every prefix count prevents overflow even on rejected
candidates. No output cells are assumed to contain the final result. -/
theorem loop_runs {w : ℕ} (s : State w) (ptr base k : ℕ) (xs : List Item)
    (a : Array Cell)
    (hr : Ready s ptr base xs.length)
    (hptr : ptr+5*xs.length<2^w) (hbase : base+5*a.size<2^w)
    (hsep : ptr+5*xs.length ≤ base ∨ base+5*a.size ≤ ptr)
    (hids : ∀ e∈xs,e.1<a.size)
    (hbound : CountBound a k) (hcount : k+xs.length<2^w)
    (hitems : ItemsAt s ptr xs) (ha : CellsAt s base a) :
    ∃ t,Runs code s t (78*xs.length+1) ∧
      Ready t (ptr+5*xs.length) base 0 ∧
      CellsAt t base (xs.foldl update a) ∧
      CountBound (xs.foldl update a) (k+xs.length) ∧
      (∀ b : Word w,Outside b base (5*a.size) → t.mem b=s.mem b) ∧
      t.bits=s.bits := by
  induction xs generalizing s ptr k a with
  | nil =>
    exact ⟨s,Runs.done hr.remaining,by simpa using hr,ha,by simpa using hbound,fun _ _=>rfl,rfl⟩
  | cons e es ih =>
    have he : e.1<a.size := hids e (by simp)
    have hc := hbound e.1 he
    obtain ⟨u,hu,hur,hua,huf,hub⟩ := body_runs s ptr base es.length e a
      hr (by simp at hptr; omega) hbase he (by simp at hcount; omega)
      (by simp at hsep; omega) hitems.1 ha
    have hues : ItemsAt u (ptr+5) es := by
      apply items_frame s u _ es hitems.2
      intro i hi
      apply huf
      unfold Outside
      rw [encode_exact _ _ (by simp at hptr; omega)]
      simp at hsep
      omega
    obtain ⟨t,ht,htr,hta,htb,htf,htbits⟩ :=
      ih u (ptr+5) (k+1) (update a e) hur
        (by simp at hptr; omega) (by simpa using hbase)
        (by simp at hsep ⊢; omega)
        (by intro p hp; simpa using hids p (by simp [hp]))
        (update_bound a e k hbound) (by simp at hcount; omega) hues hua
    have hgo : (s.get 12).val≠0 := by change regVal s 12≠0; rw [hr.remaining]; simp
    refine ⟨t,?_,?_,hta,?_,?_,htbits.trans hub⟩
    · simpa [code,show 1+77+(78*es.length+1)=78*(es.length+1)+1 by omega] using
        Runs.more hgo hu ht
    · convert htr using 1
      simp
      omega
    · simpa [List.foldl_cons,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htb
    · intro b hb
      exact (htf b (by simpa using hb)).trans (huf b (by unfold Outside at *; omega))


-- 18=number of local cells. The input and loop registers remain live.
def initSetup : List Instr := [.mov 1 11,.bin .mul 2 18 14]
def initCode : Code := .seq (block initSetup) CleanRAMOutput.fillCode
def aggregateCode : Code := .seq initCode code

theorem init_runs {w : ℕ} (s : State w) (ptr base left K : ℕ)
    (hr : Ready s ptr base left) (h18 : regVal s 18=K)
    (hbase : base+5*K<2^w) :
    ∃ t,Runs initCode s t (40*K+13) ∧ Ready t ptr base left ∧
      CellsAt t base (Array.replicate K default) ∧
      (∀ b : Word w,Outside b base (5*K) → t.mem b=s.mem b) ∧
      t.bits=s.bits := by
  have hw : 1<2^w := by have h := (s.get 14).isLt; change regVal s 14<2^w at h; rw [hr.five] at h; omega
  let u := (Instr.mov 1 11).exec s
  let v := (Instr.bin .mul 2 18 14).exec u
  have hu1 : regVal u 1=base := hr.cells
  have hu18 : regVal u 18=K := by simpa [u,Instr.exec,at_put_other] using h18
  have hu14 : regVal u 14=5 := by simpa [u,Instr.exec,at_put_other] using hr.five
  have hv2 : regVal v 2=5*K := by
    change (CleanRAMArithmetic.mul (u.get 18) (u.get 14)).val=_
    rw [mul_exact _ _ (by change regVal u 18*regVal u 14<2^w; rw [hu18,hu14]; omega)]
    change regVal u 18*regVal u 14=_
    rw [hu18,hu14]
    omega
  have hv1 : regVal v 1=base := by simpa [v,Instr.exec,at_put_other] using hu1
  let a := execBlock CleanRAMOutput.fillInit v
  obtain ⟨t,ht,hzero,hframe,htb⟩ :=
    CleanRAMOutput.fill_loop_runs a base (5*K)
      (CleanRAMOutput.fill_init v base (5*K) hw hv1 hv2) hbase
  have hruns : Runs initCode s t (40*K+13) := by
    have h := Runs.seq (block_runs initSetup s)
      (Runs.seq (block_runs CleanRAMOutput.fillInit v) ht)
    simpa [initCode,initSetup,CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,
      show 1+5+(1+5+(8*(5*K)+1))=40*K+13 by omega] using h
  have hreg (r : Reg) (hp : preserves r initCode) : regVal t r=regVal s r :=
    congrArg Fin.val (run_frame hruns hp)
  have hpres (r : Reg) (h1 : r≠1) (h2 : r≠2) (h3 : r≠3) (h4 : r≠4) :
      preserves r initCode := by
    simp [initCode,initSetup,CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,
      CleanRAMOutput.fillLoop,CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,
      preserves,preservesInstr,block,h1,h2,h3,h4]
  have hv' (r : Reg) (h1 : r≠1) (h2 : r≠2) (h3 : r≠3) (h4 : r≠4) :
      regVal t r=regVal s r := hreg r (hpres r h1 h2 h3 h4)
  refine ⟨t,hruns,⟨(hv' 10 (by decide) (by decide) (by decide) (by decide)).trans hr.pointer,
    (hv' 11 (by decide) (by decide) (by decide) (by decide)).trans hr.cells,
    (hv' 12 (by decide) (by decide) (by decide) (by decide)).trans hr.remaining,
    (hv' 13 (by decide) (by decide) (by decide) (by decide)).trans hr.one,
    (hv' 14 (by decide) (by decide) (by decide) (by decide)).trans hr.five⟩,?_,hframe,htb⟩
  intro i hi
  have hi' : i<K := by simpa using hi
  rw [getElem!_pos (Array.replicate K (default : Cell)) i hi,Array.getElem_replicate]
  constructor
  · exact hzero (5*i) (by omega)
  · intro j
    have hj := j.isLt
    have hz := hzero (5*i+1+j.val) (by omega)
    change t.mem (encode w (base+5*i+1+j.val))=encode w 0
    simpa [Nat.add_assoc] using hz

theorem initial_bound (K : ℕ) : CountBound (Array.replicate K default) 0 := by
  intro i hi
  rw [getElem!_pos (Array.replicate K (default : Cell)) i hi,Array.getElem_replicate]
  decide

/-- Initialization followed by the actual fixed scan, refining the
complete source histogram construction from uninitialized output RAM. -/
theorem aggregate_runs {w : ℕ} (s : State w) (ptr base K : ℕ) (xs : List Item)
    (hr : Ready s ptr base xs.length) (h18 : regVal s 18=K)
    (hptr : ptr+5*xs.length<2^w) (hbase : base+5*K<2^w)
    (hsep : ptr+5*xs.length ≤ base ∨ base+5*K ≤ ptr)
    (hids : ∀ e∈xs,e.1<K) (hitems : ItemsAt s ptr xs) :
    ∃ t,Runs aggregateCode s t (40*K+78*xs.length+15) ∧
      CellsAt t base (aggregate K xs) ∧
      (∀ b : Word w,Outside b base (5*K) → t.mem b=s.mem b) ∧
      t.bits=s.bits := by
  obtain ⟨u,hu,hur,hua,huf,hub⟩ := init_runs s ptr base xs.length K hr h18 hbase
  have hui : ItemsAt u ptr xs := by
    apply items_frame s u ptr xs hitems
    intro i hi
    apply huf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega
  obtain ⟨t,ht,_,hta,_,htf,htb⟩ :=
    loop_runs u ptr base 0 xs (Array.replicate K default) hur hptr
      (by simpa using hbase) (by simpa using hsep)
      (by simpa using hids) (initial_bound K) (by omega) hui hua
  refine ⟨t,?_,hta,?_,htb.trans hub⟩
  · simpa [aggregateCode,show 1+(40*K+13)+(78*xs.length+1)=40*K+78*xs.length+15 by omega] using
      Runs.seq hu ht
  · intro b hb
    exact (htf b (by simpa using hb)).trans (huf b hb)

open ResearchQuestions CleanCandidateLocalScore CleanNearRuntime
open CleanNearLengthScan CleanNearIndex CleanConcreteComposition
open CleanDictionaryMatcher CleanReadDictionary

/-- An actual candidate-local item contains a valid class ID by
construction of the source zip, independently of whether the candidate
passes any of the statistical filters. -/
theorem item_id_bound (D : DNAGenome) (L K : ℕ)
    (ids : Fin D.len → Fin K) (m : Matcher) (e : Item)
    (he : e∈items D L K ids m) : e.1<K := by
  obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp he
  unfold items at hi heq
  rw [List.getElem_zip,List.getElem_ofFn] at heq
  rw [←heq]
  exact (ids _).isLt

/-- For a concrete enumerated near candidate, the fully operational
zero-and-aggregate pass costs at most 370L steps. The input records are
the exact source class-ID / matcher-report zip; their construction is
still a separate obligation. -/
theorem actual_near_histogram_runs {n L t : ℕ}
    (s : State (width n L)) (ptr base : ℕ) (D : DNAGenome)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hD : D∈nearList L n t x) :
    let I := indexer minStart L D
    let M := fromDictionary (CleanFixedTrie.build (sampleRecords x y z))
    let xs := items D L I.capacity I.ids M
    Ready s ptr base D.len →
    regVal s 18=I.capacity →
    ptr+5*D.len<2^width n L →
    base+5*I.capacity<2^width n L →
    (ptr+5*D.len ≤ base ∨ base+5*I.capacity≤ptr) →
    ItemsAt s ptr xs →
    ∃ u k,Runs aggregateCode s u k ∧ k≤370*L ∧
      CellsAt u base (localCells D L I.capacity I.ids M) ∧
      (∀ b : Word (width n L),Outside b base (5*I.capacity) → u.mem b=s.mem b) ∧
      u.bits=s.bits := by
  dsimp only
  intro hr h18 hp hb hs hm
  let I := indexer minStart L D
  let M := fromDictionary (CleanFixedTrie.build (sampleRecords x y z))
  let xs := items D L I.capacity I.ids M
  have hlen : xs.length=D.len := items_length D L I.capacity I.ids M (by omega)
  have hheight := nearList_cap L n t x D hD
  have hhalf := CleanLinearRuntime.nearRmax_le_half L n t
  have hK := indexer_cap minStart L D
  change I.capacity≤2*(D.len+L-1)+1 at hK
  obtain ⟨u,hu,hcells,hframe,hbits⟩ :=
    aggregate_runs s ptr base I.capacity xs (by rw [hlen]; exact hr)
      h18 (by rw [hlen]; exact hp) hb (by rw [hlen]; exact hs)
      (fun e he => item_id_bound D L I.capacity I.ids M e he) hm
  exact ⟨u,_,hu,by rw [hlen]; omega,hcells,hframe,hbits⟩

#print axioms item_id_bound
#print axioms actual_near_histogram_runs
#print axioms init_runs
#print axioms aggregate_runs

#print axioms body_runs
#print axioms loop_runs

#print axioms head_runs
#print axioms advance_runs
end AssemblyP1.CleanRAMLocalHistogram
