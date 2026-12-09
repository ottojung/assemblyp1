import AssemblyP1.CleanRAMMachine

/-! Actual fixed register program for the capped confidence decoder.
A read of EOF costs an instruction, and saturation does not read a
single additional bit. The proof does not assume the numerical value
of the complete (possibly very long) bit tape fits in a word. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMDecode
open CleanRAMMachine CleanRAMArithmetic CleanLinearRuntime

-- Registers: 0 cap, 1 accumulated value, 2 next bit, 3 input valid,
-- 4 loop flag, 6 constant two.
def setup : List Instr := [.imm 6 2,.bin .lt 4 1 0]
def advance : List Instr :=
  [.bin .mul 1 1 6,.bin .add 1 1 2,.bin .lt 4 1 0]
def clamp : Code := .branch 4 .skip (.prim (.mov 1 0))
def body : Code :=
  .seq (.prim (.readBit 2 3))
    (.branch 3 (.seq (block advance) clamp) (.prim (.imm 4 0)))
def code : Code := .seq (block setup) (.loop 4 body)

def regVal {w : ℕ} (s : State w) (r : Reg) : ℕ := (s.get r).val

-- Fixed small registers reduce by the literal Fin equality decision.
@[simp] theorem at_put_same {w : ℕ} (s : State w) (r : Reg) (v : Word w) :
    regVal (s.put r v) r=v.val := by simp [regVal]

theorem at_put_other {w : ℕ} (s : State w) (r q : Reg) (v : Word w)
    (h : q≠r) : regVal (s.put r v) q=regVal s q := by
  rw [regVal,get_put_other _ _ _ _ h]
  rfl

theorem lt_val {w : ℕ} (a b : Word w) (hw : 1<2^w) :
    (Bin.eval .lt a b).val=(if a.val<b.val then 1 else 0) := by
  unfold Bin.eval
  apply encode_exact
  split <;> omega

structure Ready {w : ℕ} (n acc : ℕ) (bs : List Bool) (s : State w) : Prop where
  cap : regVal s 0=n+1
  value : regVal s 1=acc
  two : regVal s 6=2
  flag : regVal s 4=(if acc≤n then 1 else 0)
  tape : s.bits=bs

theorem setup_ready {w : ℕ} (n acc : ℕ) (s : State w)
    (hw : 2*n+3<2^w) (hc : regVal s 0=n+1) (ha : regVal s 1=acc) :
    Ready n acc s.bits (execBlock setup s) := by
  have h2 : 2<2^w := by omega
  have h1 : 1<2^w := by omega
  have ht : regVal ((Instr.imm 6 2).exec s) 6=2 := by
    simp [Instr.exec,encode_exact _ _ h2]
  let t := (Instr.imm 6 2).exec s
  have htc : regVal t 0=n+1 := by simpa [t,Instr.exec,at_put_other] using hc
  have hta : regVal t 1=acc := by simpa [t,Instr.exec,at_put_other] using ha
  change Ready n acc s.bits ((Instr.bin .lt 4 1 0).exec t)
  constructor
  · simpa [Instr.exec,at_put_other] using htc
  · simpa [Instr.exec,at_put_other] using hta
  · simpa [Instr.exec,at_put_other,t] using ht
  · change (Bin.eval .lt (t.get 1) (t.get 0)).val=_
    rw [lt_val _ _ h1]
    change (if regVal t 1<regVal t 0 then 1 else 0)=_
    rw [hta,htc]
    simp only [Nat.lt_succ_iff]
  · rfl

/-- Actual success branch, including the clamp branch. -/
theorem body_cons {w : ℕ} (n acc : ℕ) (b : Bool) (bs : List Bool)
    (s : State w) (hw : 2*n+3<2^w) (ha : acc≤n)
    (hr : Ready n acc (b::bs) s) :
    ∃ t k, Runs body s t k ∧
      Ready n (min (2*acc+(if b then 1 else 0)) (n+1)) bs t ∧
      t.mem=s.mem ∧ k≤16 := by
  let a := if b then 1 else 0
  have hab : a≤1 := by cases b <;> decide
  have h1 : 1<2^w := by omega
  have hread : (Instr.readBit 2 3).exec s =
      ({s with bits := bs}.put 2 (encode w a)).put 3 (encode w 1) := by
    simp [Instr.exec,hr.tape,a]
  let r := (Instr.readBit 2 3).exec s
  have hrc : regVal r 0=n+1 := by simpa [r,hread,regVal,State.get,State.put,Function.update] using hr.cap
  have hra : regVal r 1=acc := by simpa [r,hread,regVal,State.get,State.put,Function.update] using hr.value
  have hrb : regVal r 2=a := by
    have hb : a<2^w := by omega
    simp [r,hread,at_put_other,encode_exact _ _ hb]
  have hrok : regVal r 3=1 := by simp [r,hread,encode_exact _ _ h1]
  have hr2 : regVal r 6=2 := by simpa [r,hread,regVal,State.get,State.put,Function.update] using hr.two
  have hrt : r.bits=bs := by simp [r,hread,State.put]
  have hrm : r.mem=s.mem := by simp [r,hread,State.put]
  let u := (Instr.bin .mul 1 1 6).exec r
  have hua : regVal u 1=2*acc := by
    change (CleanRAMArithmetic.mul (r.get 1) (r.get 6)).val=_
    rw [mul_exact _ _ (by change regVal r 1*regVal r 6<2^w; rw [hra,hr2]; omega)]
    change regVal r 1*regVal r 6=_
    rw [hra,hr2,Nat.mul_comm]
  have huc : regVal u 0=n+1 := by simpa [u,Instr.exec,at_put_other] using hrc
  have hub : regVal u 2=a := by simpa [u,Instr.exec,at_put_other] using hrb
  have hu2 : regVal u 6=2 := by simpa [u,Instr.exec,at_put_other] using hr2
  let v := (Instr.bin .add 1 1 2).exec u
  have hva : regVal v 1=2*acc+a := by
    change (CleanRAMArithmetic.add (u.get 1) (u.get 2)).val=_
    rw [add_exact _ _ (by change regVal u 1+regVal u 2<2^w; rw [hua,hub]; omega)]
    change regVal u 1+regVal u 2=_
    rw [hua,hub]
  have hvc : regVal v 0=n+1 := by simpa [v,Instr.exec,at_put_other] using huc
  have hv2 : regVal v 6=2 := by simpa [v,Instr.exec,at_put_other] using hu2
  let q := (Instr.bin .lt 4 1 0).exec v
  have hqa : regVal q 1=2*acc+a := by simpa [q,Instr.exec,at_put_other] using hva
  have hqc : regVal q 0=n+1 := by simpa [q,Instr.exec,at_put_other] using hvc
  have hq2 : regVal q 6=2 := by simpa [q,Instr.exec,at_put_other] using hv2
  have hqf : regVal q 4=(if 2*acc+a<n+1 then 1 else 0) := by
    change (Bin.eval .lt (v.get 1) (v.get 0)).val=_
    rw [lt_val _ _ h1]
    change (if regVal v 1<regVal v 0 then 1 else 0)=_
    rw [hva,hvc]
  have hqt : q.bits=bs := hrt
  have hqm : q.mem=s.mem := hrm
  have hp : Runs (block advance) r q 7 := block_runs advance r
  have hreadRun := Runs.prim (.readBit 2 3) s
  by_cases hc : 2*acc+a<n+1
  · have hf : regVal q 4≠0 := by rw [hqf,ite_eq_left hc]; decide
    have hk : Runs clamp q q 2 := Runs.yes hf (Runs.skip q)
    have hbody : Runs body s q 13 :=
      Runs.seq hreadRun (Runs.yes (by change regVal r 3≠0; rw [hrok]; decide) (Runs.seq hp hk))
    refine ⟨q,13,hbody,?_,hqm,by decide⟩
    rw [min_eq_left hc.le]
    exact ⟨hqc,hqa,hq2,by rw [hqf,ite_eq_left hc,ite_eq_left (by omega)],hqt⟩
  · let t := (Instr.mov 1 0).exec q
    have hf : regVal q 4=0 := by rw [hqf,ite_eq_right hc]
    have hk : Runs clamp q t 2 := Runs.no hf (Runs.prim (.mov 1 0) q)
    have hbody : Runs body s t 13 :=
      Runs.seq hreadRun (Runs.yes (by change regVal r 3≠0; rw [hrok]; decide) (Runs.seq hp hk))
    refine ⟨t,13,hbody,?_,hqm,by decide⟩
    rw [min_eq_right (by omega)]
    constructor
    · simpa [t,Instr.exec,at_put_other] using hqc
    · simpa [t,Instr.exec,regVal] using hqc
    · simpa [t,Instr.exec,at_put_other] using hq2
    · simpa [t,Instr.exec,at_put_other] using hf
    · exact hqt

theorem body_nil {w : ℕ} (n acc : ℕ) (s : State w) (hr : Ready n acc [] s) :
    ∃ t, Runs body s t 4 ∧ regVal t 4=0 ∧ regVal t 1=acc ∧ t.bits=[] ∧ t.mem=s.mem := by
  have h0 : 0<2^w := by positivity
  let r := (Instr.readBit 2 3).exec s
  have hr0 : regVal r 3=0 := by simp [r,Instr.exec,hr.tape,encode_exact _ _ h0]
  let t := (Instr.imm 4 0).exec r
  refine ⟨t,Runs.seq (Runs.prim (.readBit 2 3) s) (Runs.no hr0 (Runs.prim (.imm 4 0) r)),?_,?_,?_,?_⟩
  · simp [t,Instr.exec,encode_exact _ _ h0]
  · simpa [t,r,Instr.exec,hr.tape,at_put_other] using hr.value
  · simp [t,r,Instr.exec,hr.tape,State.put]
  · simp [t,r,Instr.exec,hr.tape,State.put]

/-- The loop agrees with the source decoder and consumes exactly its
reported number of bits. The only extra possible read is an EOF test.
The cost bound does not depend on the length of the unconsumed suffix. -/
theorem loop_runs {w : ℕ} (n acc : ℕ) (bs : List Bool) (s : State w)
    (hw : 2*n+3<2^w) (ha : acc≤n+1) (hr : Ready n acc bs s) :
    ∃ t k, Runs (.loop 4 body) s t k ∧
      regVal t 1=(decodeGo n acc bs).1 ∧
      t.bits=bs.drop (decodeGo n acc bs).2 ∧
      t.mem=s.mem ∧ k≤18*(decodeGo n acc bs).2+6 := by
  induction bs generalizing acc s with
  | nil =>
    by_cases h : acc≤n
    · have hf : regVal s 4≠0 := by rw [hr.flag,ite_eq_left h]; decide
      obtain ⟨t,hb,hflag,hv,ht,hm⟩ := body_nil n acc s hr
      exact ⟨t,6,Runs.more hf hb (Runs.done hflag),by simpa [decodeGo] using hv,
        by simpa using ht,hm,by simp [decodeGo]⟩
    · have hf : regVal s 4=0 := by rw [hr.flag,ite_eq_right h]
      exact ⟨s,1,Runs.done hf,by simpa [decodeGo] using hr.value,
        by simpa [decodeGo] using hr.tape,rfl,by simp [decodeGo]⟩
  | cons b bs ih =>
    by_cases h : acc≤n
    · have hf : regVal s 4≠0 := by rw [hr.flag,ite_eq_left h]; decide
      let a := min (2*acc+(if b then 1 else 0)) (n+1)
      obtain ⟨u,c,hu,hready,hm,hc⟩ := body_cons n acc b bs s hw h hr
      obtain ⟨t,k,ht,hv,htape,hm',hk⟩ := ih a u (min_le_right _ _) hready
      refine ⟨t,1+c+k,Runs.more hf hu ht,?_,?_,hm'.trans hm,?_⟩
      · simpa [decodeGo,show ¬n<acc by omega,a] using hv
      · simpa [decodeGo,show ¬n<acc by omega,a,List.drop_succ_cons] using htape
      · simp only [decodeGo,show ¬n<acc by omega,ite_false]
        change 1+c+k≤18*((decodeGo n a bs).2+1)+6
        omega
    · have hf : regVal s 4=0 := by rw [hr.flag,ite_eq_right h]
      refine ⟨s,1,Runs.done hf,?_,?_,rfl,?_⟩ <;>
        simp [decodeGo,show n<acc by omega,hr.value,hr.tape]

theorem code_runs {w : ℕ} (n : ℕ) (s : State w)
    (hw : 2*n+3<2^w) (hc : regVal s 0=n+1) (ha : regVal s 1=0) :
    ∃ t k, Runs code s t k ∧ regVal t 1=(decodeCapped n s.bits).1 ∧
      t.bits=s.bits.drop (decodeCapped n s.bits).2 ∧ t.mem=s.mem ∧
      k≤18*(decodeCapped n s.bits).2+12 := by
  let u := execBlock setup s
  obtain ⟨t,k,h,hv,ht,hm,hk⟩ := loop_runs n 0 s.bits u hw (by omega)
    (setup_ready n 0 s hw hc ha)
  exact ⟨t,6+k,Runs.seq (block_runs setup s) h,hv,ht,hm,by
    unfold decodeCapped
    omega⟩

theorem code_logarithmic {w : ℕ} (n : ℕ) (s : State w)
    (hw : 2*n+3<2^w) (hc : regVal s 0=n+1) (ha : regVal s 1=0)
    (hn : 0<n) (hbs : s.bits=[] ∨ ∃ bs,s.bits=true::bs) :
    ∃ t k, Runs code s t k ∧ regVal t 1=(decodeCapped n s.bits).1 ∧
      k≤18*(Nat.log 2 n+2)+12 := by
  obtain ⟨t,k,h,hv,_,_,hk⟩ := code_runs n s hw hc ha
  refine ⟨t,k,h,hv,?_⟩
  rcases hbs with hb|⟨bs,hb⟩
  · simp [hb,decodeCapped,decodeGo] at hk
    omega
  · have h := decodeCapped_cost_le_log n bs hn
    rw [hb] at hk
    omega

#print axioms code_runs
#print axioms code_logarithmic
end AssemblyP1.CleanRAMDecode
