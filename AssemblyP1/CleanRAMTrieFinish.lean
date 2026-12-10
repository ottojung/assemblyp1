import AssemblyP1.CleanRAMTrieNewTerminal

/-! The terminal operation of Dictionary.add. A fixed program reads the
ID word, returns the old ID for an existing terminal or allocates the next
ID for an absent terminal, and increments exactly one histogram counter.
The theorem does not assume the branch condition as a machine input. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMTrieFinish
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMNumeric CleanRAMRegisterFrame
open CleanFixedTrie CleanRAMTrieLookup CleanRAMTrieBump
open CleanRAMCopy (Outside)

def readID : List Instr :=
  [.imm 19 4,.bin .add 19 0 19,.load 19 19]
def returnID : List Arith := [.imm 14 1,.bin .sub 20 19 14]
def oldCode : Code := .seq (block (returnID.map Arith.instr)) CleanRAMTrieBump.code
def code : Code :=
  .seq (block readID) (.branch 19 oldCode CleanRAMTrieNewTerminal.code)

def newEntry (v : Option Entry) (next : ℕ) (b : Block) : Entry :=
  (v.getD ⟨next,0,0,0⟩).bump b

def nextID (v : Option Entry) (next : ℕ) : ℕ :=
  if v.isSome then next else next+1

def returnedID (v : Option Entry) (next : ℕ) : ℕ :=
  (v.getD ⟨next,0,0,0⟩).id

theorem read_runs {w : ℕ} (s : State w) (p : ℕ)
    (hp : p+8<2^w) (h0 : regVal s 0=p) :
    ∃ t,Runs (block readID) s t 7 ∧ regVal t 19=cell s.mem (p+4) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let a := (Instr.imm 19 4).exec s
  have ha19 : regVal a 19=4 := by
    simp [a,Instr.exec,encode_exact _ _ (by omega : 4<2^w)]
  have ha0 : regVal a 0=p := by simpa [a,Instr.exec,at_put_other] using h0
  let c := (Instr.bin .add 19 0 19).exec a
  have hc19 : regVal c 19=p+4 := by
    change (CleanRAMArithmetic.add (a.get 0) (a.get 19)).val=_
    rw [add_exact _ _ (by change regVal a 0+regVal a 19<2^w; rw [ha0,ha19]; omega)]
    change regVal a 0+regVal a 19=_
    rw [ha0,ha19]
  let t := (Instr.load 19 19).exec c
  refine ⟨t,block_runs readID s,?_,rfl,rfl⟩
  change (c.mem (c.get 19)).val=_
  rw [get_of_regVal c 19 _ hc19 (by omega)]
  rfl

theorem old_runs {w : ℕ} (s : State w) (p next : ℕ) (e : Entry) (b : Block)
    (hp : p+8<2^w) (hf : selected e b+1<2^w)
    (h0 : regVal s 0=p) (h10 : regVal s 10=blockNo b)
    (h18 : regVal s 18=next) (h19 : regVal s 19=e.id+1)
    (hv : TerminalAt s.mem p (some e)) :
    ∃ t,Runs oldCode s t 21 ∧ TerminalAt t.mem p (some (e.bump b)) ∧
      regVal t 18=next ∧ regVal t 20=e.id ∧
      (∀ a : Word w,Outside a (p+4) 4 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  have he : e.id+1<2^w := h19 ▸ (s.get 19).isLt
  have hs : Safe w returnID (regVal s) := by
    simp [returnID,Safe,Arith.result,Arith.update,Arith.dst,natEval,h19,
      show 1<2^w by omega,show e.id<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines returnID s hs
  have hu0 : regVal u 0=p := by rw [hur]; simp [returnID,calculate,Arith.update,Arith.dst,h0]
  have hu10 : regVal u 10=blockNo b := by rw [hur]; simp [returnID,calculate,Arith.update,Arith.dst,h10]
  have hu18 : regVal u 18=next := by rw [hur]; simp [returnID,calculate,Arith.update,Arith.dst,h18]
  have hu20 : regVal u 20=e.id := by
    rw [hur]
    simp [returnID,calculate,Arith.result,Arith.update,Arith.dst,natEval,h19]
  obtain ⟨t,ht,htt,htf,htb⟩ := bump_runs u p e b hp hf hu0 hu10 (by rw [hum]; exact hv)
  have hframe (r : Reg) (hr : r=18 ∨ r=20) : regVal t r=regVal u r := by
    have hpr : preserves r CleanRAMTrieBump.code := by
      rcases hr with rfl|rfl <;> simp [CleanRAMTrieBump.code,instructions,block,preserves,preservesInstr]
    exact congrArg Fin.val (run_frame ht hpr)
  refine ⟨t,Runs.seq hu ht,htt,(hframe 18 (by simp)).trans hu18,
    (hframe 20 (by simp)).trans hu20,?_,htb.trans hub⟩
  intro a ha
  have hne : a≠encode w (p+5+blockNo b) := by
    intro he'
    have hh := congrArg Fin.val he'
    have hb := blockNo_le b
    rw [encode_exact _ _ (by omega : p+5+blockNo b<2^w)] at hh
    unfold Outside at ha
    omega
  exact (htf a hne).trans (congrFun hum a)

theorem finish_runs {w : ℕ} (s : State w) (p next : ℕ) (v : Option Entry) (b : Block)
    (hp : p+8<2^w) (hn : next+1<2^w)
    (hf : ∀ e,v=some e → selected e b+1<2^w)
    (h0 : regVal s 0=p) (h10 : regVal s 10=blockNo b)
    (h18 : regVal s 18=next) (hv : TerminalAt s.mem p v) :
    ∃ t k,Runs code s t k ∧ k≤78 ∧
      TerminalAt t.mem p (some (newEntry v next b)) ∧
      regVal t 18=nextID v next ∧ regVal t 20=returnedID v next ∧
      (∀ a : Word w,Outside a (p+4) 4 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,huid,hum,hub⟩ := read_runs s p hp h0
  have hpres (r : Reg) (hr : r≠19) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (by simp [readID,block,preserves,preservesInstr,hr]))
  have hu0 := (hpres 0 (by decide)).trans h0
  have hu10 := (hpres 10 (by decide)).trans h10
  have hu18 := (hpres 18 (by decide)).trans h18
  cases v with
  | none =>
    have hzero : regVal u 19=0 := huid.trans hv
    obtain ⟨t,ht,htt,ht18,ht20,htf,htb⟩ :=
      CleanRAMTrieNewTerminal.new_runs u p next b hp hn hu0 hu18 hu10
    exact ⟨t,78,Runs.seq hu (Runs.no hzero ht),by decide,htt,ht18,ht20,
      fun a ha => (htf a ha).trans (congrFun hum a),htb.trans hub⟩
  | some e =>
    have he : regVal u 19=e.id+1 := huid.trans hv.1
    obtain ⟨t,ht,htt,ht18,ht20,htf,htb⟩ :=
      old_runs u p next e b hp (hf e rfl) hu0 hu10 hu18 he (by rw [hum]; exact hv)
    have hgo : (u.get 19).val≠0 := by change regVal u 19≠0; omega
    exact ⟨t,30,Runs.seq hu (Runs.yes hgo ht),by decide,htt,ht18,ht20,
      fun a ha => (htf a ha).trans (congrFun hum a),htb.trans hub⟩

theorem finish_preserves_free : preserves 16 code := by
  simp [code,readID,oldCode,returnID,CleanRAMTrieNewTerminal.code,
    CleanRAMTrieNewTerminal.initCode,CleanRAMTrieNewTerminal.setup,CleanRAMTrieNewTerminal.writeID,
    CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,CleanRAMOutput.fillLoop,
    CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,CleanRAMTrieBump.code,instructions,
    block,preserves,preservesInstr,Arith.instr]

/-- The endpoint's source-level results agree with Dictionary.add. -/
theorem source_result (d : Dictionary) (b : Block) (xs : List (Fin 4)) :
    (d.add b xs).1.root=CleanFixedTrie.insert d.root (newEntry (lookup d.root xs) d.next b) xs ∧
      (d.add b xs).1.next=nextID (lookup d.root xs) d.next ∧
      (d.add b xs).2=returnedID (lookup d.root xs) d.next := by
  cases he : lookup d.root xs <;> simp [Dictionary.add,he,newEntry,nextID,returnedID]

#print axioms finish_runs
#print axioms source_result
end AssemblyP1.CleanRAMTrieFinish

