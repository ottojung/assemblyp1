import AssemblyP1.CleanRAMTrieTerminal

/-! Existing-terminal histogram increment. One addressed count word
is read, incremented, and written; the ID and all other cells are
unchanged. This certifies the terminal operation in Dictionary.add,
not yet the insertion of a missing path or global tree ownership. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMTrieBump
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMTrieLookup CleanFixedTrie

def blockNo : Block → ℕ
  | .first => 0
  | .second => 1
  | .third => 2

def selected (e : Entry) : Block → ℕ
  | .first => e.first
  | .second => e.second
  | .third => e.third

theorem blockNo_le (b : Block) : blockNo b≤2 := by cases b <;> decide

theorem selected_at {w : ℕ} (mem : Mem w) (p : ℕ) (e : Entry) (b : Block)
    (hr : TerminalAt mem p (some e)) :
    cell mem (p+5+blockNo b)=selected e b := by
  change cell mem (p+4)=e.id+1 ∧ cell mem (p+5)=e.first ∧
    cell mem (p+6)=e.second ∧ cell mem (p+7)=e.third at hr
  cases b with
  | first => exact hr.2.1
  | second => simpa [blockNo,selected,Nat.add_assoc] using hr.2.2.1
  | third => simpa [blockNo,selected,Nat.add_assoc] using hr.2.2.2

-- 0 terminal pointer, 10 histogram selector. Scratch 11..14.
def instructions : List Instr :=
  [.imm 13 5,.imm 14 1,.bin .add 11 0 13,.bin .add 11 11 10,
   .load 12 11,.bin .add 12 12 14,.store 11 12]
def code : Code := block instructions

theorem bump_mem {w : ℕ} (s : State w) (p : ℕ) (e : Entry) (b : Block)
    (hp : p+8<2^w) (hf : selected e b+1<2^w)
    (h0 : regVal s 0=p) (h10 : regVal s 10=blockNo b)
    (hr : TerminalAt s.mem p (some e)) :
    ∃ t,Runs code s t 15 ∧
      t.mem=Function.update s.mem (encode w (p+5+blockNo b)) (encode w (selected e b+1)) ∧
      t.bits=s.bits := by
  let a := (Instr.imm 13 5).exec s
  let c := (Instr.imm 14 1).exec a
  have hc0 : regVal c 0=p := by simpa [c,a,Instr.exec,at_put_other] using h0
  have hc13 : regVal c 13=5 := by
    simp [c,a,Instr.exec,at_put_other,encode_exact _ _ (show 5<2^w by omega)]
  have hc14 : regVal c 14=1 := by
    simp [c,Instr.exec,encode_exact _ _ (show 1<2^w by omega)]
  let d := (Instr.bin .add 11 0 13).exec c
  have hd11 : regVal d 11=p+5 := by
    change (CleanRAMArithmetic.add (c.get 0) (c.get 13)).val=_
    rw [add_exact _ _ (by change regVal c 0+regVal c 13<2^w; rw [hc0,hc13]; omega)]
    change regVal c 0+regVal c 13=_
    rw [hc0,hc13]
  have hd10 : regVal d 10=blockNo b := by simpa [d,c,a,Instr.exec,at_put_other] using h10
  let u := (Instr.bin .add 11 11 10).exec d
  have hblock := blockNo_le b
  have hu11 : regVal u 11=p+5+blockNo b := by
    change (CleanRAMArithmetic.add (d.get 11) (d.get 10)).val=_
    rw [add_exact _ _ (by change regVal d 11+regVal d 10<2^w; rw [hd11,hd10]; omega)]
    change regVal d 11+regVal d 10=_
    rw [hd11,hd10]
  have huaddr := get_of_regVal u 11 (p+5+blockNo b) hu11 (by omega)
  let v := (Instr.load 12 11).exec u
  have hv12 : regVal v 12=selected e b := by
    change (u.mem (u.get 11)).val=_
    rw [huaddr]
    exact selected_at s.mem p e b hr
  have hv14 : regVal v 14=1 := by simpa [v,u,d,Instr.exec,at_put_other] using hc14
  let q := (Instr.bin .add 12 12 14).exec v
  have hq12 : regVal q 12=selected e b+1 := by
    change (CleanRAMArithmetic.add (v.get 12) (v.get 14)).val=_
    rw [add_exact _ _ (by change regVal v 12+regVal v 14<2^w; rw [hv12,hv14]; exact hf)]
    change regVal v 12+regVal v 14=_
    rw [hv12,hv14]
  have hq11 : regVal q 11=p+5+blockNo b := by simpa [q,v,Instr.exec,at_put_other] using hu11
  let t := (Instr.store 11 12).exec q
  have haddr := get_of_regVal q 11 _ hq11 (by omega)
  have hval := get_of_regVal q 12 _ hq12 hf
  refine ⟨t,block_runs instructions s,?_,rfl⟩
  change Function.update q.mem (q.get 11) (q.get 12)=_
  rw [haddr,hval]
  rfl

theorem cell_update_eq {w : ℕ} (mem : Mem w) (p x : ℕ) (hx : x<2^w) :
    cell (Function.update mem (encode w p) (encode w x)) p=x := by
  simp [cell,encode_exact _ _ hx]

theorem cell_update_ne {w : ℕ} (mem : Mem w) (p q x : ℕ)
    (hp : p<2^w) (hq : q<2^w) (hne : q≠p) :
    cell (Function.update mem (encode w p) (encode w x)) q=cell mem q := by
  have he : encode w q≠encode w p := by
    intro h
    apply hne
    have hv := congrArg Fin.val h
    rwa [encode_exact _ _ hq,encode_exact _ _ hp] at hv
  unfold cell
  rw [Function.update_of_ne he]

theorem terminal_bump {w : ℕ} (mem : Mem w) (p : ℕ) (e : Entry) (b : Block)
    (hp : p+8<2^w) (hf : selected e b+1<2^w)
    (hr : TerminalAt mem p (some e)) :
    TerminalAt (Function.update mem (encode w (p+5+blockNo b)) (encode w (selected e b+1))) p
      (some (e.bump b)) := by
  have hblock := blockNo_le b
  let addr := p+5+blockNo b
  let x := selected e b+1
  let m := Function.update mem (encode w addr) (encode w x)
  have heq : cell m addr=x := cell_update_eq mem addr x hf
  have hne (i : ℕ) (hi : i<8) (hn : p+i≠addr) : cell m (p+i)=cell mem (p+i) :=
    cell_update_ne mem addr (p+i) x (by dsimp [addr]; omega) (by omega) hn
  change TerminalAt m p (some (e.bump b))
  change cell mem (p+4)=e.id+1 ∧ cell mem (p+5)=e.first ∧
    cell mem (p+6)=e.second ∧ cell mem (p+7)=e.third at hr
  change cell m (p+4)=(e.bump b).id+1 ∧ cell m (p+5)=(e.bump b).first ∧
    cell m (p+6)=(e.bump b).second ∧ cell m (p+7)=(e.bump b).third
  have h4 := hne 4 (by decide) (by dsimp [addr]; omega)
  refine ⟨by rw [h4,bump_id]; exact hr.1,?_,?_,?_⟩
  all_goals cases b <;> simp [Entry.bump,blockNo,selected,addr,x] at heq hne ⊢
  all_goals first
    | exact heq
    | exact (hne 5 (by decide) (by omega)).trans hr.2.1
    | exact (hne 6 (by decide) (by omega)).trans hr.2.2.1
    | exact (hne 7 (by decide) (by omega)).trans hr.2.2.2

theorem bump_runs {w : ℕ} (s : State w) (p : ℕ) (e : Entry) (b : Block)
    (hp : p+8<2^w) (hf : selected e b+1<2^w)
    (h0 : regVal s 0=p) (h10 : regVal s 10=blockNo b)
    (hr : TerminalAt s.mem p (some e)) :
    ∃ t,Runs code s t 15 ∧ TerminalAt t.mem p (some (e.bump b)) ∧
      (∀ a : Word w,a≠encode w (p+5+blockNo b) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨t,ht,hm,hb⟩ := bump_mem s p e b hp hf h0 h10 hr
  refine ⟨t,ht,?_,?_,hb⟩
  · rw [hm]
    exact terminal_bump s.mem p e b hp hf hr
  · intro a ha
    rw [hm,Function.update_of_ne ha]

#print axioms bump_runs
end AssemblyP1.CleanRAMTrieBump
