import AssemblyP1.CleanRAMFlattenChild
import AssemblyP1.CleanRAMLocalHistogram

/-! Copy the four terminal payload words from a trie row to the
flattened terminal table. An absent terminal is explicitly zero-filled,
since the source representation only requires its ID word to be zero. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFlattenPayload
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement CleanRAMTrieLookup CleanFixedTrie
open CleanRAMLocalHistogram
open CleanRAMCopy (Outside)

-- 24 current trie node, 29 output payload pointer. Scratch 0..5.
def setup : List Instr :=
  [.imm 0 4,.bin .add 0 24 0,.mov 1 29,.imm 2 4,.imm 4 1,.load 5 0]
def code : Code := .seq (block setup)
  (.branch 5 CleanRAMCopy.code CleanRAMOutput.fillCode)

theorem setup_runs {w : ℕ} (s : State w) (p dst : ℕ)
    (hp : p+8<2^w) (hd : dst+4<2^w)
    (h24 : regVal s 24=p) (h29 : regVal s 29=dst) :
    ∃ t,Runs (block setup) s t 13 ∧ CleanRAMCopy.Ready t (p+4) dst 4 ∧
      regVal t 5=cell s.mem (p+4) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.imm 0 4).exec s
  let v := (Instr.bin .add 0 24 0).exec u
  have hu24 : regVal u 24=p := by simpa [u,Instr.exec,at_put_other] using h24
  have hu0 : regVal u 0=4 := by simp [u,Instr.exec,encode_exact _ _ (by omega : 4<2^w)]
  have hv0 : regVal v 0=p+4 := by
    change (CleanRAMArithmetic.add (u.get 24) (u.get 0)).val=_
    rw [add_exact _ _ (by change regVal u 24+regVal u 0<2^w; omega)]
    exact congrArg₂ (·+·) hu24 hu0
  let a := execBlock [.mov 1 29,.imm 2 4,.imm 4 1] v
  have ha0 : regVal a 0=p+4 := by simpa [a,execBlock,Instr.exec,at_put_other] using hv0
  have ha1 : regVal a 1=dst := by
    simpa [a,v,u,execBlock,Instr.exec,at_put_other,regVal,State.get,State.put,Function.update] using h29
  have ha2 : regVal a 2=4 := by simp [a,execBlock,Instr.exec,at_put_other,encode_exact _ _ (by omega : 4<2^w)]
  have ha4 : regVal a 4=1 := by simp [a,execBlock,Instr.exec,encode_exact _ _ (by omega : 1<2^w)]
  let t := (Instr.load 5 0).exec a
  have ht5 : regVal t 5=cell s.mem (p+4) := by
    change (a.mem (a.get 0)).val=_
    rw [get_of_regVal a 0 _ ha0 (by omega)]
    rfl
  exact ⟨t,block_runs _ _,⟨by simpa [t,Instr.exec,at_put_other] using ha0,
    by simpa [t,Instr.exec,at_put_other] using ha1,
    by simpa [t,Instr.exec,at_put_other] using ha2,
    by simpa [t,Instr.exec,at_put_other] using ha4⟩,ht5,rfl,rfl⟩

theorem word_cell {w : ℕ} (m : Word w → Word w) (a v : ℕ)
    (h : cell m a=v) : m (encode w a)=encode w v := by
  apply Fin.ext
  have hv : v<2^w := by rw [←h]; exact (m _).isLt
  exact h.trans (encode_exact _ _ hv).symm

theorem payload_source {w : ℕ} (s : State w) (p : ℕ) (e : Entry)
    (h : TerminalAt s.mem p (some e)) :
    PayloadAt s (p+4) (some e) := by
  intro a
  fin_cases a
  · exact word_cell _ _ _ h.1
  · exact word_cell _ _ _ h.2.1
  · exact word_cell _ _ _ h.2.2.1
  · exact word_cell _ _ _ h.2.2.2

theorem payload_runs {w : ℕ} (s : State w) (p dst : ℕ) (v : Option Entry)
    (hp : p+8<2^w) (hd : dst+4<2^w)
    (hsep : p+8≤dst ∨ dst+4≤p+4)
    (ht : TerminalAt s.mem p v)
    (h24 : regVal s 24=p) (h29 : regVal s 29=dst) :
    ∃ t k,Runs code s t k ∧ k≤64 ∧ PayloadAt t dst v ∧
      (∀ a : Word w,Outside a dst 4 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hu5,hum,hub⟩ := setup_runs s p dst hp hd h24 h29
  cases v with
  | none =>
    have hz : (u.get 5).val=0 := hu5.trans ht
    let a := execBlock CleanRAMOutput.fillInit u
    obtain ⟨t,ht',htc,htf,htb⟩ := CleanRAMOutput.fill_loop_runs a dst 4
      (CleanRAMOutput.fill_init u dst 4 (by omega) hur.dest hur.count) hd
    have hrun : Runs CleanRAMOutput.fillCode u t 39 :=
      Runs.seq (block_runs CleanRAMOutput.fillInit u) ht'
    refine ⟨t,54,Runs.seq hu (Runs.no hz hrun),by decide,?_,?_,htb.trans hub⟩
    · intro j
      simpa [payloadWord] using htc j.val j.isLt
    · intro x hx
      exact (htf x hx).trans (congrFun hum x)
  | some e =>
    have hgo : (u.get 5).val≠0 := by
      change regVal u 5≠0
      rw [hu5,ht.1]
      omega
    obtain ⟨t,ht',_,htc,htf,htb⟩ := CleanRAMCopy.loop_runs u (p+4) dst 4 hur (by omega) hd (by omega)
    refine ⟨t,64,Runs.seq hu (Runs.yes hgo ht'),by decide,?_,?_,htb.trans hub⟩
    · intro j
      rw [htc j.val j.isLt,hum]
      exact payload_source s p e ht j
    · intro a ha
      exact (htf a ha).trans (congrFun hum a)

theorem preserves_high (r : Reg) (hr : 5<r.val) : preserves r code := by
  have h0 : r≠0 := by intro he; subst r; simp at hr
  have h1 : r≠1 := by intro he; subst r; simp at hr
  have h2 : r≠2 := by intro he; subst r; simp at hr
  have h3 : r≠3 := by intro he; subst r; simp at hr
  have h4 : r≠4 := by intro he; subst r; simp at hr
  have h5 : r≠5 := by intro he; subst r; simp at hr
  simp [code,setup,CleanRAMCopy.code,CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,
    CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,CleanRAMOutput.fillLoop,
    CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,block,preserves,preservesInstr,h0,h1,h2,h3,h4,h5]

#print axioms payload_runs
end AssemblyP1.CleanRAMFlattenPayload

