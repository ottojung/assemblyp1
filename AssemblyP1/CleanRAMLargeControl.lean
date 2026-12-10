import AssemblyP1.CleanRAMLargeControlMem

/-! Persistent controller layout. The sixteen cells immediately preceding
the shared log region hold static graph parameters, the scan cursor, and
a sign/magnitude incumbent. No candidate-sized data is copied on update. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeControl
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMSpill
open CleanRAMLargeControlMem CleanRAMRegisterFrame
open CleanRAMSelection
variable {w : ℕ}

structure Inc where
  mag : ℕ
  sign : ℕ
  valid : ℕ
  height : ℕ

def Inc.words (a : Inc) : List ℕ := [a.mag,a.sign,a.valid,a.height]
def Inc.value (a : Inc) : Option (ℕ×ℤ) :=
  if a.valid=0 then none else
    some (a.height,if a.sign=0 then (a.mag:ℤ) else -(a.mag:ℤ))
def Inc.empty : Inc := ⟨0,0,0,0⟩
def Inc.fromRegs (s : State w) : Inc :=
  ⟨regVal s 24,regVal s 25,regVal s 26,regVal s 27⟩
def Inc.Fits (w : ℕ) (a : Inc) : Prop := ∀ v∈a.words,v<2^w

theorem inc_fromRegs (s : State w) : (Inc.fromRegs s).value=incumbent s := rfl
theorem inc_fits (s : State w) : (Inc.fromRegs s).Fits w := by
  intro v hv
  simp [Inc.words,Inc.fromRegs] at hv
  rcases hv with rfl|rfl|rfl|rfl <;> exact (s.get _).isLt

def staticRegs : List Reg := [0,1,2,3,16,14,27,28,17]
def graphRegs : List Reg := [16,14,27,28,17]
def cursorRegs : List Reg := [18,23]
def incRegs : List Reg := [24,25,26,27]

structure StaticAt (s : State w) (d n L K logs arc p C E : ℕ) : Prop where
  head : ValuesAt s d 0 [n,L,K,logs]
  graph : ValuesAt s d 4 [arc,p,C,E,n/3]

structure DynamicAt (s : State w) (d h left : ℕ) (a : Inc) : Prop where
  cursor : ValuesAt s d 9 [h,left]
  inc : ValuesAt s d 11 a.words
  baseReg : regVal s 31=d
  leftReg : regVal s 23=left

theorem StaticAt.descriptor {s : State w} {d n L K logs arc p C E : ℕ}
    (hs : StaticAt s d n L K logs arc p C E) :
    CleanRAMLargeEvalSetup.Descriptor s d n L K logs := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa using value_at s d 0 [n,L,K,logs] hs.head 0 (by simp)
  · simpa using value_at s d 0 [n,L,K,logs] hs.head 1 (by simp)
  · simpa using value_at s d 0 [n,L,K,logs] hs.head 2 (by simp)
  · simpa using value_at s d 0 [n,L,K,logs] hs.head 3 (by simp)

def loadCode : Code := .seq (restoreCode 4 graphRegs)
  (.seq (restoreCode 9 cursorRegs) (.prim (.mov 24 31)))

structure Loaded (s : State w) (d arc p C E m h left : ℕ) : Prop where
  arcReg : regVal s 16=arc
  payloadReg : regVal s 14=p
  capacityReg : regVal s 27=C
  edgesReg : regVal s 28=E
  trainReg : regVal s 17=m
  heightReg : regVal s 18=h
  leftReg : regVal s 23=left
  descReg : regVal s 24=d

theorem load_controller_runs (s : State w) (d n L K logs arc p C E h left : ℕ)
    (a : Inc) (hs : StaticAt s d n L K logs arc p C E) (hd : DynamicAt s d h left a)
    (hf : d+16<2^w)
    (hgraph : ∀ v∈[arc,p,C,E,n/3],v<2^w)
    (hheight : h<2^w) (hleft : left<2^w) :
    ∃ t,Runs loadCode s t 61 ∧
      Loaded t d arc p C E (n/3) h left ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hum,hub,huf⟩ := load_runs s d 4 graphRegs [arc,p,C,E,n/3] hd.baseReg
    (by simp [graphRegs]; omega) (by decide) (by decide) (by rfl) hgraph hs.graph
  have hu31 := (huf 31 (by decide) (by decide)).trans hd.baseReg
  have huc : ValuesAt u d 9 [h,left] := by intro j; rw [hum]; exact hd.cursor j
  obtain ⟨v,hv,hvr,hvm,hvb,hvf⟩ := load_runs u d 9 cursorRegs [h,left] hu31
    (by simp [cursorRegs]; omega) (by decide) (by decide) (by rfl)
    (by intro q hq; simp at hq; rcases hq with rfl|rfl <;> assumption) huc
  have hv31 := (hvf 31 (by decide) (by decide)).trans hu31
  let t := (Instr.mov 24 31).exec v
  have htf (r : Reg) (hr : r≠24) : regVal t r=regVal v r :=
    congrArg Fin.val (instr_frame r (.mov 24 31) v hr)
  have hframe (r : Reg) (hr : r≠24) (h30 : r≠30) (hc : r∉cursorRegs) :
      regVal t r=regVal u r := (htf r hr).trans (hvf r h30 hc)
  change [regVal u 16,regVal u 14,regVal u 27,regVal u 28,regVal u 17]=_ at hur
  simp only [List.cons.injEq, and_true] at hur
  change [regVal v 18,regVal v 23]=_ at hvr
  simp only [List.cons.injEq, and_true] at hvr
  refine ⟨t,Runs.seq hu (Runs.seq hv (Runs.prim _ _)),?_,hvm.trans hum,hvb.trans hub⟩
  exact ⟨(hframe 16 (by decide) (by decide) (by decide)).trans hur.1,
    (hframe 14 (by decide) (by decide) (by decide)).trans hur.2.1,
    (hframe 27 (by decide) (by decide) (by decide)).trans hur.2.2.1,
    (hframe 28 (by decide) (by decide) (by decide)).trans hur.2.2.2.1,
    (hframe 17 (by decide) (by decide) (by decide)).trans hur.2.2.2.2,
    (htf 18 (by decide)).trans hvr.1,(htf 23 (by decide)).trans hvr.2,hv31⟩

theorem static_frame {s t : State w} {d n L K logs arc p C E : ℕ}
    (hs : StaticAt s d n L K logs arc p C E) (hf : d+16<2^w)
    (hm : ∀ x : Word w,x.val<d+9 → t.mem x=s.mem x) :
    StaticAt t d n L K logs arc p C E := by
  refine ⟨?_,?_⟩
  · exact values_before s t d 0 (d+9) _ hs.head (by simp) (by omega) hm
  · exact values_before s t d 4 (d+9) _ hs.graph (by simp) (by omega) hm

#print axioms load_controller_runs
end AssemblyP1.CleanRAMLargeControl
