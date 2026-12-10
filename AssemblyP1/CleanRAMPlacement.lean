import AssemblyP1.CleanRAMDecode
import AssemblyP1.CleanPlacementScan

/-! Word-RAM overlap scan for the actual near placement predicate.
Both reads remain in the shared input memory; only addresses and
one-letter values are loaded, never a whole word in one operation. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMPlacement
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanPlacementScan ResearchQuestions

-- Register 0/1: input addresses; 2: remaining count; 3: result;
-- 4: constant one; 5/6: current DNA words.
def init : List Instr := [.imm 3 1,.imm 4 1]
def compareCells : List Instr := [.load 5 0,.load 6 1,.bin .eq 3 5 6]
def advanceCells : List Instr :=
  [.bin .add 0 0 4,.bin .add 1 1 4,.bin .sub 2 2 4]
def body : Code :=
  .seq (block compareCells) (.branch 3 (block advanceCells) (.prim (.imm 2 0)))
def code : Code := .seq (block init) (.loop 2 body)

def EqualCells {w : ℕ} (s : State w) (a b count : ℕ) : Prop :=
  ∀ i<count,s.mem (encode w (a+i))=s.mem (encode w (b+i))

theorem equalCells_zero {w : ℕ} (s : State w) (a b : ℕ) :
    EqualCells s a b 0 := by
  intro i hi
  omega

theorem equalCells_succ {w : ℕ} (s : State w) (a b count : ℕ) :
    EqualCells s a b (count+1) ↔
      s.mem (encode w a)=s.mem (encode w b) ∧ EqualCells s (a+1) (b+1) count := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega),?_⟩
    intro i hi
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (i+1) (by omega)
  · rintro ⟨h0,h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h i (by omega)

structure Ready {w : ℕ} (a b count : ℕ) (s : State w) : Prop where
  first : regVal s 0=a
  second : regVal s 1=b
  left : regVal s 2=count
  result : regVal s 3=1
  one : regVal s 4=1

theorem get_of_regVal {w : ℕ} (s : State w) (r : Reg) (x : ℕ)
    (h : regVal s r=x) (hx : x<2^w) : s.get r=encode w x := by
  apply Fin.ext
  exact h.trans (encode_exact _ _ hx).symm

theorem init_ready {w : ℕ} (s : State w) (a b count : ℕ)
    (hw : 1<2^w) (ha : regVal s 0=a) (hb : regVal s 1=b)
    (hc : regVal s 2=count) : Ready a b count (execBlock init s) := by
  constructor
  · simpa [init,execBlock,Instr.exec,at_put_other] using ha
  · simpa [init,execBlock,Instr.exec,at_put_other] using hb
  · simpa [init,execBlock,Instr.exec,at_put_other] using hc
  · simp [init,execBlock,Instr.exec,at_put_other,encode_exact _ _ hw]
  · simp [init,execBlock,Instr.exec,encode_exact _ _ hw]

/-- Every successful comparison advances both pointers and decrements
remaining count. Failed comparisons terminate the loop immediately. -/
theorem compare_step {w : ℕ} (s : State w) (a b count : ℕ)
    (hw : 1<2^w) (ha : a+count+1<2^w) (hb : b+count+1<2^w)
    (hr : Ready a b (count+1) s) :
    ∃ t k, Runs body s t k ∧ t.mem=s.mem ∧ t.bits=s.bits ∧ k≤17 ∧
      (if s.mem (encode w a)=s.mem (encode w b) then
        Ready (a+1) (b+1) count t else regVal t 2=0 ∧ regVal t 3=0) := by
  let p := (Instr.load 5 0).exec s
  let q := (Instr.load 6 1).exec p
  let r := (Instr.bin .eq 3 5 6).exec q
  have h0 := get_of_regVal s 0 a hr.first (by omega)
  have h1 := get_of_regVal s 1 b hr.second (by omega)
  have hp5 : p.get 5=s.mem (encode w a) := by simp [p,Instr.exec,h0]
  have hp1 : p.get 1=s.get 1 := by simp [p,Instr.exec,get_put_other]
  have hq5 : q.get 5=s.mem (encode w a) := by simpa [q,Instr.exec,get_put_other] using hp5
  have hq6 : q.get 6=s.mem (encode w b) := by
    change (p.put 6 (p.mem (p.get 1))).get 6=_
    rw [get_put_same,hp1,h1]
    rfl
  have hr0 : regVal r 0=a := by simpa [r,q,p,Instr.exec,at_put_other] using hr.first
  have hr1 : regVal r 1=b := by simpa [r,q,p,Instr.exec,at_put_other] using hr.second
  have hr2 : regVal r 2=count+1 := by simpa [r,q,p,Instr.exec,at_put_other] using hr.left
  have hr4 : regVal r 4=1 := by simpa [r,q,p,Instr.exec,at_put_other] using hr.one
  have hrf : regVal r 3=(if s.mem (encode w a)=s.mem (encode w b) then 1 else 0) := by
    change (Bin.eval .eq (q.get 5) (q.get 6)).val=_
    rw [hq5,hq6]
    unfold Bin.eval
    apply encode_exact
    split <;> omega
  have hrun : Runs (block compareCells) s r 7 := block_runs compareCells s
  by_cases he : s.mem (encode w a)=s.mem (encode w b)
  · let u := (Instr.bin .add 0 0 4).exec r
    let v := (Instr.bin .add 1 1 4).exec u
    let t := (Instr.bin .sub 2 2 4).exec v
    have hu0 : regVal u 0=a+1 := by
      change (CleanRAMArithmetic.add (r.get 0) (r.get 4)).val=_
      rw [add_exact _ _ (by change regVal r 0+regVal r 4<2^w; rw [hr0,hr4]; omega)]
      change regVal r 0+regVal r 4=_
      rw [hr0,hr4]
    have hu1 : regVal u 1=b := by simpa [u,Instr.exec,at_put_other] using hr1
    have hu4 : regVal u 4=1 := by simpa [u,Instr.exec,at_put_other] using hr4
    have hv1 : regVal v 1=b+1 := by
      change (CleanRAMArithmetic.add (u.get 1) (u.get 4)).val=_
      rw [add_exact _ _ (by change regVal u 1+regVal u 4<2^w; rw [hu1,hu4]; omega)]
      change regVal u 1+regVal u 4=_
      rw [hu1,hu4]
    have hv2 : regVal v 2=count+1 := by simpa [v,u,Instr.exec,at_put_other] using hr2
    have hv4 : regVal v 4=1 := by simpa [v,Instr.exec,at_put_other] using hu4
    have ht2 : regVal t 2=count := by
      change (CleanRAMArithmetic.sub (v.get 2) (v.get 4)).val=_
      rw [sub_exact]
      change regVal v 2-regVal v 4=_
      rw [hv2,hv4]
      omega
    have hf : regVal r 3=1 := by rw [hrf,ite_eq_left he]
    have hg : (r.get 3).val≠0 := by change regVal r 3≠0; rw [hf]; decide
    have hbody : Runs body s t 16 := Runs.seq hrun (Runs.yes hg (block_runs advanceCells r))
    refine ⟨t,16,hbody,rfl,rfl,by decide,?_⟩
    rw [ite_eq_left he]
    constructor
    · simpa [t,v,Instr.exec,at_put_other] using hu0
    · simpa [t,Instr.exec,at_put_other] using hv1
    · exact ht2
    · simpa [t,v,u,Instr.exec,at_put_other] using hf
    · simpa [t,Instr.exec,at_put_other] using hv4
  · let t := (Instr.imm 2 0).exec r
    have hf : regVal r 3=0 := by rw [hrf,ite_eq_right he]
    have hbody : Runs body s t 10 := Runs.seq hrun (Runs.no hf (Runs.prim (.imm 2 0) r))
    refine ⟨t,10,hbody,rfl,rfl,by decide,?_⟩
    rw [ite_eq_right he]
    exact ⟨by simp [t,Instr.exec,encode_exact _ _ (by positivity : 0<2^w)],
      by simpa [t,Instr.exec,at_put_other] using hf⟩

theorem loop_runs {w : ℕ} (s : State w) (a b count : ℕ)
    (hw : 1<2^w) (ha : a+count<2^w) (hb : b+count<2^w)
    (hr : Ready a b count s) :
    ∃ t k, Runs (.loop 2 body) s t k ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      (regVal t 3=1 ↔ EqualCells s a b count) ∧ k≤18*count+1 := by
  induction count generalizing s a b with
  | zero =>
    exact ⟨s,1,Runs.done hr.left,rfl,rfl,⟨fun _=>equalCells_zero _ _ _,fun _=>hr.result⟩,by omega⟩
  | succ count ih =>
    have hgo : (s.get 2).val≠0 := by change regVal s 2≠0; rw [hr.left]; omega
    obtain ⟨t,k,ht,hm,hbits,hk,hs⟩ := compare_step s a b count hw (by omega) (by omega) hr
    by_cases he : s.mem (encode w a)=s.mem (encode w b)
    · rw [ite_eq_left he] at hs
      obtain ⟨u,c,hu,hum,hub,hresult,hc⟩ := ih t (a+1) (b+1) (by omega) (by omega) hs
      refine ⟨u,1+k+c,Runs.more hgo ht hu,hum.trans hm,hub.trans hbits,?_,by omega⟩
      rw [hresult,equalCells_succ]
      simp only [he,true_and,EqualCells,hm]
    · rw [ite_eq_right he] at hs
      refine ⟨t,1+k+1,Runs.more hgo ht (Runs.done hs.1),hm,hbits,?_,by omega⟩
      rw [hs.2,equalCells_succ]
      simp [he]

theorem code_runs {w : ℕ} (s : State w) (a b count : ℕ)
    (hw : 1<2^w) (ha : a+count<2^w) (hb : b+count<2^w)
    (h0 : regVal s 0=a) (h1 : regVal s 1=b) (h2 : regVal s 2=count) :
    ∃ t k, Runs code s t k ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      (regVal t 3=1 ↔ EqualCells s a b count) ∧ k≤18*count+7 := by
  let u := execBlock init s
  obtain ⟨t,k,ht,hm,hbits,hr,hk⟩ := loop_runs u a b count hw ha hb
    (init_ready s a b count hw h0 h1 h2)
  exact ⟨t,6+k,Runs.seq (block_runs init s) ht,hm,hbits,hr,by omega⟩

/-- Explicit input region: a DNA base takes one word. -/
def ReadAt {w L : ℕ} (s : State w) (a : ℕ) (u : DNARead L) : Prop :=
  ∀ i : Fin L,s.mem (encode w (a+i.val))=encode w (u i).val

theorem read_equal_iff {w L : ℕ} (s : State w) (a b d : ℕ)
    (u v : DNARead L) (hd : d≤L) (hw : 4≤2^w)
    (hu : ReadAt s a u) (hv : ReadAt s b v) :
    EqualCells s (a+d) b (L-d) ↔ agreeScan L d u v=true := by
  rw [agreeScan_iff]
  constructor
  · intro h i hi
    let j : Fin L := ⟨i.val-d,by have := i.isLt; omega⟩
    have hh := h (i.val-d) (by have := i.isLt; omega)
    have ha : a+d+(i.val-d)=a+i.val := by omega
    rw [ha,hu i,show s.mem (encode w (b+(i.val-d)))=encode w (v j).val from hv j] at hh
    apply Fin.ext
    have he := congrArg Fin.val hh
    rw [encode_exact _ _ ((u i).isLt.trans_le hw),encode_exact _ _ ((v j).isLt.trans_le hw)] at he
    exact he
  · intro h i hi
    let p : Fin L := ⟨d+i,by omega⟩
    let q : Fin L := ⟨i,by omega⟩
    have he := h p (by dsimp [p]; omega)
    have he' : u p=v q := by
      convert he using 2
      apply Fin.ext
      dsimp [p,q]
      omega
    rw [Nat.add_assoc,show s.mem (encode w (a+(d+i)))=encode w (u p).val from hu p,
      show s.mem (encode w (b+i))=encode w (v q).val from hv q,he']

theorem actual_overlap_runs {w L : ℕ} (s : State w) (a b d : ℕ)
    (u v : DNARead L) (hd : d≤L) (hw : 4≤2^w)
    (ha : a+L<2^w) (hb : b+L<2^w)
    (hu : ReadAt s a u) (hv : ReadAt s b v)
    (h0 : regVal s 0=a+d) (h1 : regVal s 1=b) (h2 : regVal s 2=L-d) :
    ∃ t k, Runs code s t k ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      (regVal t 3=1 ↔ agreeScan L d u v=true) ∧ k≤18*(L-d)+7 := by
  obtain ⟨t,k,ht,hm,hbits,hr,hk⟩ := code_runs s (a+d) b (L-d) (by omega)
    (by omega) (by omega) h0 h1 h2
  exact ⟨t,k,ht,hm,hbits,hr.trans (read_equal_iff s a b d u v hd hw hu hv),hk⟩

#print axioms actual_overlap_runs
end AssemblyP1.CleanRAMPlacement
