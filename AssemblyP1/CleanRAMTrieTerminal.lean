import AssemblyP1.CleanRAMTrieLookup
import AssemblyP1.CleanRAMRegisterFrame

/-! Finish dictionary lookup by reading the terminal record. ID+1=0
means absence; no unbounded natural or source-level Entry is stored
in a single word. The three histogram words are returned separately. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMTrieTerminal
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMTrieLookup CleanFixedTrie CleanRAMRegisterFrame

def startFields : List Instr := [.imm 4 1,.imm 5 4,.bin .add 5 0 5,.load 6 5]
def readFields : List Instr :=
  [.bin .add 5 5 4,.load 7 5,.bin .add 5 5 4,.load 8 5,.bin .add 5 5 4,.load 9 5]
def terminalCode : Code :=
  .branch 0 (.seq (block startFields) (block readFields)) (.prim (.imm 6 0))
def lookupCode : Code := .seq walkCode terminalCode

def result {w : ℕ} (s : State w) : Option Entry :=
  if regVal s 6=0 then none else
    some ⟨regVal s 6-1,regVal s 7,regVal s 8,regVal s 9⟩

theorem start_values {w : ℕ} (s : State w) (p : ℕ)
    (hp : p+8<2^w) (h0 : regVal s 0=p) :
    let t := execBlock startFields s
    regVal t 4=1 ∧ regVal t 5=p+4 ∧ regVal t 6=cell s.mem (p+4) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let a := (Instr.imm 4 1).exec s
  let b := (Instr.imm 5 4).exec a
  let c := (Instr.bin .add 5 0 5).exec b
  let t := (Instr.load 6 5).exec c
  have hb0 : regVal b 0=p := by simpa [b,a,Instr.exec,at_put_other] using h0
  have hb4 : regVal b 4=1 := by
    simp [b,a,Instr.exec,at_put_other,encode_exact _ _ (show 1<2^w by omega)]
  have hb5 : regVal b 5=4 := by
    simp [b,Instr.exec,encode_exact _ _ (show 4<2^w by omega)]
  have hc5 : regVal c 5=p+4 := by
    change (CleanRAMArithmetic.add (b.get 0) (b.get 5)).val=_
    rw [add_exact _ _ (by change regVal b 0+regVal b 5<2^w; rw [hb0,hb5]; omega)]
    change regVal b 0+regVal b 5=_
    rw [hb0,hb5]
  have ht6 : regVal t 6=cell s.mem (p+4) := by
    change (c.mem (c.get 5)).val=_
    rw [get_of_regVal c 5 (p+4) hc5 (by omega)]
    rfl
  change regVal t 4=1 ∧ regVal t 5=p+4 ∧ regVal t 6=cell s.mem (p+4) ∧ t.mem=s.mem ∧ t.bits=s.bits
  exact ⟨by simpa [t,c,Instr.exec,at_put_other] using hb4,
    by simpa [t,Instr.exec,at_put_other] using hc5,ht6,rfl,rfl⟩

/-- Two instructions advancing the field pointer and loading a word,
used three times in the fixed terminal code. -/
theorem next_field {w : ℕ} (s : State w) (p : ℕ) (r : Reg)
    (hr4 : r≠4) (hr5 : r≠5)
    (hp : p+1<2^w) (h4 : regVal s 4=1) (h5 : regVal s 5=p) :
    let t := execBlock [.bin .add 5 5 4,.load r 5] s
    regVal t r=cell s.mem (p+1) ∧ regVal t 4=1 ∧ regVal t 5=p+1 ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let a := (Instr.bin .add 5 5 4).exec s
  let t := (Instr.load r 5).exec a
  have ha : regVal a 5=p+1 := by
    change (CleanRAMArithmetic.add (s.get 5) (s.get 4)).val=_
    rw [add_exact _ _ (by change regVal s 5+regVal s 4<2^w; rw [h5,h4]; exact hp)]
    change regVal s 5+regVal s 4=_
    rw [h5,h4]
  have ha4 : regVal a 4=1 := by simpa [a,Instr.exec,at_put_other] using h4
  have ht : regVal t r=cell s.mem (p+1) := by
    change regVal (a.put r (a.mem (a.get 5))) r=_
    rw [at_put_same,get_of_regVal a 5 (p+1) ha hp]
    rfl
  change regVal t r=_ ∧ regVal t 4=1 ∧ regVal t 5=p+1 ∧ t.mem=s.mem ∧ t.bits=s.bits
  exact ⟨ht,by simpa [t,Instr.exec,at_put_other _ _ _ _ hr4.symm] using ha4,
    by simpa [t,Instr.exec,at_put_other _ _ _ _ hr5.symm] using ha,rfl,rfl⟩

theorem fields_values {w : ℕ} (s : State w) (p : ℕ) (hp : p+8<2^w)
    (h0 : regVal s 0=p) :
    let t := execBlock readFields (execBlock startFields s)
    regVal t 6=cell s.mem (p+4) ∧ regVal t 7=cell s.mem (p+5) ∧
      regVal t 8=cell s.mem (p+6) ∧ regVal t 9=cell s.mem (p+7) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let a := execBlock startFields s
  obtain ⟨ha4,ha5,ha6,ham,hab⟩ := start_values s p hp h0
  let b := execBlock [.bin .add 5 5 4,.load 7 5] a
  obtain ⟨hb7,hb4,hb5,hbm,hbb⟩ := next_field a (p+4) 7 (by decide) (by decide) (by omega) ha4 ha5
  let c := execBlock [.bin .add 5 5 4,.load 8 5] b
  obtain ⟨hc8,hc4,hc5,hcm,hcb⟩ := next_field b (p+5) 8 (by decide) (by decide) (by omega) hb4 hb5
  let t := execBlock [.bin .add 5 5 4,.load 9 5] c
  obtain ⟨ht9,_,_,htm,htb⟩ := next_field c (p+6) 9 (by decide) (by decide) (by omega) hc4 hc5
  change regVal t 6=_ ∧ regVal t 7=_ ∧ regVal t 8=_ ∧ regVal t 9=_ ∧ t.mem=s.mem ∧ t.bits=s.bits
  have hb6 : regVal b 6=regVal a 6 := by simp [b,execBlock,Instr.exec,at_put_other]
  have hc6 : regVal c 6=regVal b 6 := by simp [c,execBlock,Instr.exec,at_put_other]
  have ht6 : regVal t 6=regVal c 6 := by simp [t,execBlock,Instr.exec,at_put_other]
  have hc7 : regVal c 7=regVal b 7 := by simp [c,execBlock,Instr.exec,at_put_other]
  have ht7 : regVal t 7=regVal c 7 := by simp [t,execBlock,Instr.exec,at_put_other]
  have ht8 : regVal t 8=regVal c 8 := by simp [t,execBlock,Instr.exec,at_put_other]
  exact ⟨by rw [ht6,hc6,hb6,ha6],
    by rw [ht7,hc7,hb7,ham],
    by rw [ht8,hc8,hbm,ham],
    by rw [ht9,hcm,hbm,ham],
    htm.trans (hcm.trans (hbm.trans ham)),htb.trans (hcb.trans (hbb.trans hab))⟩

theorem terminal_runs {w : ℕ} (s : State w) (p : ℕ) (r : Trie Entry)
    (h0 : regVal s 0=p) (hr : TreeAt s.mem p r) :
    ∃ t k,Runs terminalCode s t k ∧ result t=CleanFixedTrie.value r ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧ k≤24 := by
  by_cases hp : p=0
  · have hzero : regVal s 0=0 := h0.trans hp
    have he := null_tree s.mem r (by simpa [hp] using hr)
    let t := (Instr.imm 6 0).exec s
    have h6 : regVal t 6=0 := by simp [t,Instr.exec,encode_exact _ _ (by positivity : 0<2^w)]
    exact ⟨t,2,Runs.no hzero (Runs.prim (.imm 6 0) s),
      by simp [result,h6,he,CleanFixedTrie.value],rfl,rfl,by decide⟩
  · have hfit := nonnull_node s.mem p r hr hp
    have hvalue := terminal_at s.mem p r hr hp
    let a := execBlock startFields s
    let t := execBlock readFields a
    obtain ⟨h6,h7,h8,h9,hm,hb⟩ := fields_values s p hfit h0
    change regVal t 6=cell s.mem (p+4) at h6
    change regVal t 7=cell s.mem (p+5) at h7
    change regVal t 8=cell s.mem (p+6) at h8
    change regVal t 9=cell s.mem (p+7) at h9
    have hgo : (s.get 0).val≠0 := by change regVal s 0≠0; rw [h0]; exact hp
    have hrun : Runs terminalCode s t 24 :=
      Runs.yes hgo (Runs.seq (block_runs startFields s) (block_runs readFields a))
    refine ⟨t,24,hrun,?_,hm,hb,by decide⟩
    cases he : CleanFixedTrie.value r with
    | none =>
      rw [he] at hvalue
      change cell s.mem (p+4)=0 at hvalue
      simp [result,h6,hvalue]
    | some e =>
      rw [he] at hvalue
      change cell s.mem (p+4)=e.id+1 ∧ cell s.mem (p+5)=e.first ∧
        cell s.mem (p+6)=e.second ∧ cell s.mem (p+7)=e.third at hvalue
      simp [result,h6,h7,h8,h9,hvalue.1,hvalue.2.1,hvalue.2.2.1,hvalue.2.2.2]

theorem lookup_runs {w : ℕ} (s : State w) (p base : ℕ) (r : Trie Entry)
    (xs : List (Fin 4)) (hr : Ready s p base xs.length)
    (hrep : TreeAt s.mem p r) (htext : TextAt s.mem base xs)
    (hb : base+xs.length<2^w) :
    ∃ t k,Runs lookupCode s t k ∧ result t=lookup r xs ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧ k≤13*xs.length+26 := by
  obtain ⟨a,ka,q,u,ha,haq,har,haval,ham,hab,hka⟩ := walk_runs s p base r xs hr hrep htext hb
  obtain ⟨t,kt,ht,htv,htm,htb,hkt⟩ := terminal_runs a q u haq har
  exact ⟨t,1+ka+kt,Runs.seq ha ht,htv.trans haval,htm.trans ham,htb.trans hab,by omega⟩

#print axioms terminal_runs
#print axioms lookup_runs
end AssemblyP1.CleanRAMTrieTerminal
