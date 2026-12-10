import AssemblyP1.CleanRAMACFailStore

/-! Actual transition calculation for a flattened trie row. A positive
child word encodes child ID+1; a zero child uses the already computed
failure row, or zero for the root. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMACTransition
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement CleanACBuild CleanRAMACRowRead

def childWord : Option ℕ → ℕ
  | none => 0
  | some j => j+1

def ChildAt {w : ℕ} (s : State w) (raw : ℕ) (node : Node) : Prop :=
  ∀ a : Letter,s.mem (encode w (raw+2+a.val))=encode w (childWord (node.child.get a))

-- 0 raw node, 1 row base, 2 row ID, 3 row address,
-- 7 letter+1, 8 stride, 10 failure ID. Scratch 4,5,6,11,13.
def childAddress : List Arith := [.imm 11 1,.bin .add 11 0 11,.bin .add 11 11 7]
def loadChild : Code := .seq (block (childAddress.map Arith.instr)) (.prim (.load 13 11))
def present : Code := block [.imm 11 1,.bin .sub 4 13 11]
def missing : Code := .branch 2
  (.seq (.prim (.mov 5 10)) CleanRAMACRowRead.code)
  (.prim (.imm 4 0))
def code : Code := .seq loadChild (.branch 13 present missing)

def transition (node : Node) (rows : Array Row) (i f : ℕ) (a : Letter) : ℕ :=
  match node.child.get a with
  | some j => j
  | none => if i=0 then 0 else rows[f]!.go.get a

theorem load_runs {w : ℕ} (s : State w) (raw : ℕ) (node : Node) (a : Letter)
    (hraw : raw+6<2^w) (hc : ChildAt s raw node)
    (h0 : regVal s 0=raw) (h7 : regVal s 7=1+a.val) :
    ∃ t,Runs loadChild s t 9 ∧ t.get 13=encode w (childWord (node.child.get a)) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have ha := a.isLt
  have h1 : 1<2^w := by omega
  have h2 : raw+1<2^w := by omega
  have h3 : raw+1+(1+a.val)<2^w := by omega
  have hs : Safe w childAddress (regVal s) := by
    simp [childAddress,Safe,Arith.result,Arith.update,Arith.dst,natEval,h0,h7,h1,h2,h3]
  obtain ⟨u,hu,hv,hm,hb⟩ := block_refines childAddress s hs
  have hu11 : regVal u 11=raw+2+a.val := by
    rw [hv]
    simp [childAddress,calculate,Arith.result,Arith.update,Arith.dst,natEval,h0,h7]
    omega
  let t := (Instr.load 13 11).exec u
  have hrun : Runs loadChild s t 9 := Runs.seq hu (Runs.prim _ _)
  have ht : t.get 13=encode w (childWord (node.child.get a)) := by
    change u.mem (u.get 11)=_
    rw [get_of_regVal u 11 _ hu11 (by omega),hm]
    exact hc a
  exact ⟨t,hrun,ht,hm,hb⟩

theorem load_preserves (r : Reg) (h11 : r≠11) (h13 : r≠13) :
    preserves r loadChild := by
  simp [loadChild,childAddress,block,preserves,preservesInstr,Arith.instr,h11,h13]

theorem present_runs {w : ℕ} (s : State w) (j : ℕ)
    (hj : j+1<2^w) (h13 : s.get 13=encode w (j+1)) :
    ∃ t,Runs present s t 5 ∧ t.get 4=encode w j ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.imm 11 1).exec s
  let t := (Instr.bin .sub 4 13 11).exec u
  have hu13 : u.get 13=encode w (j+1) := by simpa [u,Instr.exec,get_put_other] using h13
  have hu11 : u.get 11=encode w 1 := by simp [u,Instr.exec]
  have ht : t.get 4=encode w j := by
    change Bin.eval .sub (u.get 13) (u.get 11)=_
    apply Fin.ext
    rw [hu13,hu11]
    change (CleanRAMArithmetic.sub (encode w (j+1)) (encode w 1)).val=_
    rw [sub_exact,encode_exact _ _ hj,encode_exact _ _ (by omega : 1<2^w),
      encode_exact _ _ (by omega : j<2^w)]
    omega
  exact ⟨t,block_runs _ _,ht,rfl,rfl⟩

theorem missing_runs {w : ℕ} (s : State w) (base i f : ℕ) (rows : Array Row) (a : Letter)
    (hrows : PrefixAt s base rows) (hspace : base+5*rows.size≤2^w)
    (hf : i≠0 → f<rows.size) (h1 : regVal s 1=base) (h2 : regVal s 2=i)
    (h7 : regVal s 7=1+a.val) (h8 : regVal s 8=5) (h10 : regVal s 10=f) :
    ∃ t k,Runs missing s t k ∧ k≤12 ∧
      t.get 4=encode w (if i=0 then 0 else rows[f]!.go.get a) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  by_cases hz : i=0
  · let t := (Instr.imm 4 0).exec s
    have hr : Runs missing s t 2 := Runs.no (by change regVal s 2=0; omega) (Runs.prim _ _)
    exact ⟨t,2,hr,by decide,by simp [t,Instr.exec,hz],rfl,rfl⟩
  · let u := (Instr.mov 5 10).exec s
    let fi : Fin rows.size := ⟨f,hf hz⟩
    have hu5 : regVal u 5=f := h10
    obtain ⟨t,ht,ht4,_,htm,htb,_⟩ :=
      prefix_read_runs u base rows fi ⟨1+a.val,by have := a.isLt; omega⟩
        hrows hspace (by simpa [u,Instr.exec,at_put_other] using h1) hu5
        (by simpa [u,Instr.exec,at_put_other] using h7)
        (by simpa [u,Instr.exec,at_put_other] using h8)
    have hrun : Runs missing s t 12 :=
      Runs.yes (by change regVal s 2≠0; omega) (Runs.seq (Runs.prim _ _) ht)
    rw [field_go] at ht4
    refine ⟨t,12,hrun,by decide,?_,htm,htb⟩
    rw [ite_eq_right hz,getElem!_pos rows f (hf hz)]
    exact ht4

theorem transition_runs {w N : ℕ} {nodes : ℕ → Node} {P : List Letter → Prop}
    {label : ℕ → List Letter} (hT : TrieContract N nodes P label)
    (s : State w) (raw base i : ℕ) (a : Letter) (hi : i<N)
    (hp : PrefixAt s base (buildRows nodes i)) (hc : ChildAt s raw (nodes i))
    (hspace : base+5*N<2^w) (hraw : raw+6<2^w)
    (h0 : regVal s 0=raw) (h1 : regVal s 1=base) (h2 : regVal s 2=i)
    (h7 : regVal s 7=1+a.val) (h8 : regVal s 8=5)
    (h10 : regVal s 10=failFor nodes (buildRows nodes i) i) :
    ∃ t k,Runs code s t k ∧ k≤23 ∧
      t.get 4=encode w ((rowFor nodes (buildRows nodes i) i).go.get a) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu13,hum,hub⟩ := load_runs s raw (nodes i) a hraw hc h0 h7
  have he : (rowFor nodes (buildRows nodes i) i).go.get a=
      transition (nodes i) (buildRows nodes i) i (failFor nodes (buildRows nodes i) i) a := by
    simp [rowFor,transition]; rfl
  rw [he]
  cases hh : (nodes i).child.get a with
  | some j =>
    have hj := (hT.child_some i a j hi hh).1
    have hjw : j+1<2^w := by omega
    rw [hh] at hu13
    change u.get 13=encode w (j+1) at hu13
    obtain ⟨t,ht,ht4,htm,htb⟩ := present_runs u j hjw hu13
    have hgo : (u.get 13).val≠0 := by rw [hu13,encode_exact _ _ hjw]; omega
    refine ⟨t,16,Runs.seq hu (Runs.yes hgo ht),by decide,?_,htm.trans hum,htb.trans hub⟩
    simpa [transition,hh] using ht4
  | none =>
    have hr (r : Reg) (h11 : r≠11) (h13 : r≠13) : regVal u r=regVal s r :=
      congrArg Fin.val (run_frame hu (load_preserves r h11 h13))
    have hp' : PrefixAt u base (buildRows nodes i) := by intro j q; rw [hum]; exact hp j q
    have hs' : base+5*(buildRows nodes i).size≤2^w := by rw [buildRows_size]; omega
    have hf : i≠0 → failFor nodes (buildRows nodes i) i<(buildRows nodes i).size := by
      intro hn
      rw [buildRows_size]
      exact prior_fail_lt hT i hi (by omega)
    obtain ⟨t,k,ht,hk,ht4,htm,htb⟩ :=
      missing_runs u base i _ (buildRows nodes i) a hp' hs' hf
        ((hr 1 (by decide) (by decide)).trans h1)
        ((hr 2 (by decide) (by decide)).trans h2)
        ((hr 7 (by decide) (by decide)).trans h7)
        ((hr 8 (by decide) (by decide)).trans h8)
        ((hr 10 (by decide) (by decide)).trans h10)
    have hzero : (u.get 13).val=0 := by rw [hu13,hh]; simp [childWord,encode]
    refine ⟨t,1+9+(1+k),Runs.seq hu (Runs.no hzero ht),by omega,?_,htm.trans hum,htb.trans hub⟩
    simpa [transition,hh] using ht4

#print axioms transition_runs
end AssemblyP1.CleanRAMACTransition

