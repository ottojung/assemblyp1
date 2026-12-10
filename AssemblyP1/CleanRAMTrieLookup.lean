import AssemblyP1.CleanRAMPlacement
import AssemblyP1.CleanFixedTrie

/-! Operational lookup for the existing fixed-alphabet read dictionary.
Null pointer zero represents the empty trie. Nonempty nodes have four
child-pointer words and four terminal words (ID+1 and three counts).
The read-only representation does not assert an allocation algorithm;
insertion and flattening are separate remaining obligations. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMTrieLookup
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanFixedTrie

abbrev Mem (w : ℕ) := Word w → Word w
def cell {w : ℕ} (mem : Mem w) (p : ℕ) : ℕ := (mem (encode w p)).val

def TerminalAt {w : ℕ} (mem : Mem w) (p : ℕ) : Option Entry → Prop
  | none => cell mem (p+4)=0
  | some e => cell mem (p+4)=e.id+1 ∧ cell mem (p+5)=e.first ∧
      cell mem (p+6)=e.second ∧ cell mem (p+7)=e.third

def TreeAt {w : ℕ} (mem : Mem w) (p : ℕ) : Trie Entry → Prop
  | .empty => p=0
  | .node v a c g t => p≠0 ∧ p+8<2^w ∧ TerminalAt mem p v ∧
      TreeAt mem (cell mem p) a ∧ TreeAt mem (cell mem (p+1)) c ∧
      TreeAt mem (cell mem (p+2)) g ∧ TreeAt mem (cell mem (p+3)) t

theorem null_tree {w : ℕ} (mem : Mem w) (r : Trie Entry) (h : TreeAt mem 0 r) :
    r=.empty := by cases r <;> simp_all [TreeAt]

theorem nonnull_node {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry)
    (h : TreeAt mem p r) (hp : p≠0) : p+8<2^w := by
  cases r with
  | empty => exact False.elim (hp h)
  | node v a c g t => exact h.2.1

theorem child_at {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry)
    (h : TreeAt mem p r) (hp : p≠0) (b : Fin 4) :
    TreeAt mem (cell mem (p+b.val)) (child r b) := by
  cases r with
  | empty => exact False.elim (hp h)
  | node v a c g t =>
    fin_cases b
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2

theorem terminal_at {w : ℕ} (mem : Mem w) (p : ℕ) (r : Trie Entry)
    (h : TreeAt mem p r) (hp : p≠0) : TerminalAt mem p (CleanFixedTrie.value r) := by
  cases r with
  | empty => exact False.elim (hp h)
  | node v a c g t => exact h.2.2.1

def TextAt {w : ℕ} (mem : Mem w) (base : ℕ) (xs : List (Fin 4)) : Prop :=
  ∀ i : Fin xs.length,cell mem (base+i.val)=(xs.get i).val

theorem text_head {w : ℕ} (mem : Mem w) (base : ℕ) (b : Fin 4)
    (bs : List (Fin 4)) (h : TextAt mem base (b::bs)) :
    cell mem base=b.val := by simpa using h ⟨0,by simp⟩

theorem text_tail {w : ℕ} (mem : Mem w) (base : ℕ) (b : Fin 4)
    (bs : List (Fin 4)) (h : TextAt mem base (b::bs)) :
    TextAt mem (base+1) bs := by
  intro i
  have hh := h ⟨i.val+1,by simp⟩
  change cell mem (base+(i.val+1))=(bs.get i).val at hh
  rw [show base+(i.val+1)=base+1+i.val by omega] at hh
  exact hh

-- 0 node pointer, 1 text pointer, 2 remaining length, 3 symbol, 4 one,
-- 5 temporary child address.
def step : List Instr :=
  [.load 3 1,.bin .add 5 0 3,.load 0 5,.bin .add 1 1 4,.bin .sub 2 2 4]
def body : Code := .branch 0 (block step) (.prim (.imm 2 0))
def walkCode : Code := .loop 2 body

structure Ready {w : ℕ} (s : State w) (p base count : ℕ) : Prop where
  ptr : regVal s 0=p
  text : regVal s 1=base
  countReg : regVal s 2=count
  one : regVal s 4=1

theorem step_runs {w : ℕ} (s : State w) (p base left : ℕ) (b : Fin 4)
    (hr : Ready s p base (left+1))
    (hp : p+8<2^w) (hb : base+1<2^w)
    (htext : cell s.mem base=b.val) :
    ∃ t,Runs (block step) s t 11 ∧
      Ready t (cell s.mem (p+b.val)) (base+1) left ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let a := (Instr.load 3 1).exec s
  have haddr := get_of_regVal s 1 base hr.text (by omega)
  have ha3 : regVal a 3=b.val := by
    change (s.mem (s.get 1)).val=_
    rw [haddr]
    exact htext
  have ha0 : regVal a 0=p := by simpa [a,Instr.exec,at_put_other] using hr.ptr
  let c := (Instr.bin .add 5 0 3).exec a
  have hc5 : regVal c 5=p+b.val := by
    change (CleanRAMArithmetic.add (a.get 0) (a.get 3)).val=_
    rw [add_exact _ _ (by change regVal a 0+regVal a 3<2^w; rw [ha0,ha3]; have := b.isLt; omega)]
    change regVal a 0+regVal a 3=_
    rw [ha0,ha3]
  let d := (Instr.load 0 5).exec c
  have hd0 : regVal d 0=cell s.mem (p+b.val) := by
    change (c.mem (c.get 5)).val=_
    rw [get_of_regVal c 5 (p+b.val) hc5 (by have := b.isLt; omega)]
    rfl
  have hd1 : regVal d 1=base := by simpa [d,c,a,Instr.exec,at_put_other] using hr.text
  have hd4 : regVal d 4=1 := by simpa [d,c,a,Instr.exec,at_put_other] using hr.one
  let e := (Instr.bin .add 1 1 4).exec d
  have he1 : regVal e 1=base+1 := by
    change (CleanRAMArithmetic.add (d.get 1) (d.get 4)).val=_
    rw [add_exact _ _ (by change regVal d 1+regVal d 4<2^w; rw [hd1,hd4]; exact hb)]
    change regVal d 1+regVal d 4=_
    rw [hd1,hd4]
  have he2 : regVal e 2=left+1 := by simpa [e,d,c,a,Instr.exec,at_put_other] using hr.countReg
  have he4 : regVal e 4=1 := by simpa [e,Instr.exec,at_put_other] using hd4
  let t := (Instr.bin .sub 2 2 4).exec e
  have ht2 : regVal t 2=left := by
    change (CleanRAMArithmetic.sub (e.get 2) (e.get 4)).val=_
    rw [sub_exact]
    change regVal e 2-regVal e 4=_
    rw [he2,he4]
    omega
  exact ⟨t,block_runs step s,
    ⟨by simpa [t,e,Instr.exec,at_put_other] using hd0,
     by simpa [t,Instr.exec,at_put_other] using he1,ht2,
     by simpa [t,Instr.exec,at_put_other] using he4⟩,rfl,rfl⟩

/-- Exact path lookup. The null-pointer branch stops without reading the
remaining text, matching the source lookup of an empty trie. -/
theorem walk_runs {w : ℕ} (s : State w) (p base : ℕ) (r : Trie Entry)
    (xs : List (Fin 4)) (hr : Ready s p base xs.length)
    (hrep : TreeAt s.mem p r) (htext : TextAt s.mem base xs)
    (hb : base+xs.length<2^w) :
    ∃ t k q u,Runs walkCode s t k ∧ regVal t 0=q ∧ TreeAt t.mem q u ∧
      CleanFixedTrie.value u=lookup r xs ∧ t.mem=s.mem ∧ t.bits=s.bits ∧ k≤13*xs.length+1 := by
  induction xs generalizing s p base r with
  | nil => exact ⟨s,1,p,r,Runs.done hr.countReg,hr.ptr,hrep,rfl,rfl,rfl,by simp⟩
  | cons b bs ih =>
    have hgo : (s.get 2).val≠0 := by change regVal s 2≠0; rw [hr.countReg]; simp
    by_cases hp : p=0
    · have hzero : regVal s 0=0 := hr.ptr.trans hp
      have he := null_tree s.mem r (by simpa [hp] using hrep)
      let t := (Instr.imm 2 0).exec s
      have ht2 : regVal t 2=0 := by simp [t,Instr.exec,encode_exact _ _ (by positivity : 0<2^w)]
      have ht0 : regVal t 0=0 := by simpa [t,Instr.exec,at_put_other] using hzero
      have ht : Runs walkCode s t 4 :=
        Runs.more hgo (Runs.no hzero (Runs.prim (.imm 2 0) s)) (Runs.done ht2)
      exact ⟨t,4,0,.empty,ht,ht0,rfl,by simp [he,CleanFixedTrie.value],rfl,rfl,by simp; omega⟩
    · have hpfit := nonnull_node s.mem p r hrep hp
      obtain ⟨v,hv,hvr,hvm,hvb⟩ := step_runs s p base bs.length b hr hpfit
        (by simp at hb; omega) (text_head s.mem base b bs htext)
      have hvr' : TreeAt v.mem (cell s.mem (p+b.val)) (child r b) := by
        rw [hvm]
        exact child_at s.mem p r hrep hp b
      have htext' : TextAt v.mem (base+1) bs := by
        rw [hvm]
        exact text_tail s.mem base b bs htext
      obtain ⟨t,k,q,u,ht,htq,htr,hval,htm,htb,hk⟩ := ih v (cell s.mem (p+b.val)) (base+1) (child r b)
        hvr hvr' htext' (by simp at hb; omega)
      have hpos : (s.get 0).val≠0 := by change regVal s 0≠0; rw [hr.ptr]; exact hp
      have hrun := Runs.more hgo (Runs.yes (b:=.prim (.imm 2 0)) hpos hv) ht
      refine ⟨t,13+k,q,u,?_,htq,htr,hval,htm.trans hvm,htb.trans hvb,?_⟩
      · simpa [walkCode,body,show ∀ k : ℕ,1+(1+11)+k=13+k by omega] using hrun
      · simp only [List.length_cons]; omega

#print axioms walk_runs
end AssemblyP1.CleanRAMTrieLookup
