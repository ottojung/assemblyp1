import AssemblyP1.CleanRAMBoothPrep

/-! Branch over the already computed candidate indices. Every leaf
only moves one or two register words, with the source next state proved
for each equality and ordering case. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMBoothChoice
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMBoothRead CleanRAMBoothPrep ResearchQuestions SourceFaithfulIs
variable {w : ℕ}

def short : List Instr := [.mov 2 14]
def fullJ : List Instr := [.mov 1 17,.mov 2 6]
def fullI : List Instr := [.mov 0 18,.mov 2 6]
def jumpJ : List Instr := [.mov 1 8,.mov 2 6]
def skipJ : List Instr := [.mov 1 21,.mov 2 6]
def jumpI : List Instr := [.mov 0 9,.mov 2 6]
def skipI : List Instr := [.mov 0 22,.mov 2 6]

def code : Code :=
  .branch 12
    (.branch 15 (block short) (.branch 16 (block fullJ) (block fullI)))
    (.branch 13 (.branch 19 (block jumpJ) (block skipJ))
      (.branch 20 (block jumpI) (block skipI)))

set_option maxHeartbeats 1500000 in
theorem choice_runs (s : State w) (D : DNAGenome) (src : ℕ) (st : CleanMinRotation.State)
    (hr : Ready s src D.len st)
    (hd : Data s D.len st (CleanMinRotation.get D.sym D.len_pos st.i st.k).val
      (CleanMinRotation.get D.sym D.len_pos st.j st.k).val) :
    ∃ t k,Runs code s t k ∧ k≤8 ∧
      Ready t src D.len (CleanMinRotation.next D.sym D.len_pos st) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let a := CleanMinRotation.get D.sym D.len_pos st.i st.k
  let b := CleanMinRotation.get D.sym D.len_pos st.j st.k
  have hz : s.get 6=0 := Fin.ext hr.zero
  have h14 : (s.get 14).val=st.k+1 := hd.k1
  have h17 : (s.get 17).val=st.j+D.len := hd.jG
  have h18 : (s.get 18).val=st.i+D.len := hd.iG
  have h8 : (s.get 8).val=st.j+st.k+1 := hd.jk
  have h9 : (s.get 9).val=st.i+st.k+1 := hd.ik
  have h21 : (s.get 21).val=st.i+1 := hd.i1
  have h22 : (s.get 22).val=st.j+1 := hd.j1
  by_cases he : a=b
  · have he' : a.val=b.val := congrArg Fin.val he
    have h12 : (s.get 12).val≠0 := by change regVal s 12≠0; rw [hd.eqFlag]; change (if a.val=b.val then 1 else 0)≠0; simp [he']
    by_cases hk : st.k+1<D.len
    · have h15 : (s.get 15).val≠0 := by change regVal s 15≠0; simp [hd.shortFlag,hk]
      refine ⟨execBlock short s,5,Runs.yes h12 (Runs.yes h15 (block_runs short s)),by decide,?_,rfl,rfl⟩
      have hn : CleanMinRotation.next D.sym D.len_pos st={st with k:=st.k+1} := by
        simp [CleanMinRotation.next,show CleanMinRotation.get D.sym D.len_pos st.i st.k=CleanMinRotation.get D.sym D.len_pos st.j st.k from he,hk]
      rw [hn]
      constructor <;> simp [short,execBlock,Instr.exec,at_put_other,at_put_same,
        hr.i,hr.j,hr.size,hr.source,hr.one,hr.zero,h14]
    · have h15 : (s.get 15).val=0 := by change regVal s 15=0; simp [hd.shortFlag,hk]
      by_cases hij : st.i<st.j
      · have h16 : (s.get 16).val≠0 := by change regVal s 16≠0; simp [hd.ijFlag,hij]
        refine ⟨execBlock fullJ s,8,Runs.yes h12 (Runs.no h15 (Runs.yes h16 (block_runs fullJ s))),by decide,?_,rfl,rfl⟩
        have hn : CleanMinRotation.next D.sym D.len_pos st=⟨st.i,st.j+D.len,0⟩ := by
          simp [CleanMinRotation.next,show CleanMinRotation.get D.sym D.len_pos st.i st.k=CleanMinRotation.get D.sym D.len_pos st.j st.k from he,hk,hij]
        rw [hn]
        constructor <;> simp [fullJ,execBlock,Instr.exec,at_put_other,at_put_same,
          hr.i,hr.size,hr.source,hr.one,hr.zero,h17,hz,get_put_other]
      · have h16 : (s.get 16).val=0 := by change regVal s 16=0; simp [hd.ijFlag,hij]
        refine ⟨execBlock fullI s,8,Runs.yes h12 (Runs.no h15 (Runs.no h16 (block_runs fullI s))),by decide,?_,rfl,rfl⟩
        have hn : CleanMinRotation.next D.sym D.len_pos st=⟨st.i+D.len,st.j,0⟩ := by
          simp [CleanMinRotation.next,show CleanMinRotation.get D.sym D.len_pos st.i st.k=CleanMinRotation.get D.sym D.len_pos st.j st.k from he,hk,hij]
        rw [hn]
        constructor <;> simp [fullI,execBlock,Instr.exec,at_put_other,at_put_same,
          hr.j,hr.size,hr.source,hr.one,hr.zero,h18,hz,get_put_other]
  · have he' : a.val≠b.val := fun h=>he (Fin.ext h)
    have h12 : (s.get 12).val=0 := by change regVal s 12=0; rw [hd.eqFlag]; change (if a.val=b.val then 1 else 0)=0; simp [he']
    have hne : CleanMinRotation.get D.sym D.len_pos st.i st.k≠CleanMinRotation.get D.sym D.len_pos st.j st.k := he
    by_cases hl : a<b
    · have hlt : a.val<b.val := hl
      have h13 : (s.get 13).val≠0 := by change regVal s 13≠0; rw [hd.ltFlag]; change (if a.val<b.val then 1 else 0)≠0; simp [hlt]
      have hl' : CleanMinRotation.get D.sym D.len_pos st.i st.k<CleanMinRotation.get D.sym D.len_pos st.j st.k := hl
      by_cases hj : st.j+st.k+1≤ st.i
      · have h19 : (s.get 19).val=0 := by change regVal s 19=0; rw [hd.jkFlag]; simp [show ¬ st.i<st.j+st.k+1 by omega]
        refine ⟨execBlock skipJ s,8,Runs.no h12 (Runs.yes h13 (Runs.no h19 (block_runs skipJ s))),by decide,?_,rfl,rfl⟩
        have hn : CleanMinRotation.next D.sym D.len_pos st=⟨st.i,st.i+1,0⟩ := by simp [CleanMinRotation.next,hne,hl',hj]
        rw [hn]
        constructor <;> simp [skipJ,execBlock,Instr.exec,at_put_other,at_put_same,
          hr.i,hr.size,hr.source,hr.one,hr.zero,h21,hz,get_put_other]
      · have h19 : (s.get 19).val≠0 := by change regVal s 19≠0; rw [hd.jkFlag]; simp [show st.i<st.j+st.k+1 by omega]
        refine ⟨execBlock jumpJ s,8,Runs.no h12 (Runs.yes h13 (Runs.yes h19 (block_runs jumpJ s))),by decide,?_,rfl,rfl⟩
        have hn : CleanMinRotation.next D.sym D.len_pos st=⟨st.i,st.j+st.k+1,0⟩ := by simp [CleanMinRotation.next,hne,hl',hj]
        rw [hn]
        constructor <;> simp [jumpJ,execBlock,Instr.exec,at_put_other,at_put_same,
          hr.i,hr.size,hr.source,hr.one,hr.zero,h8,hz,get_put_other]
    · have hlt : ¬a.val<b.val := hl
      have h13 : (s.get 13).val=0 := by change regVal s 13=0; rw [hd.ltFlag]; change (if a.val<b.val then 1 else 0)=0; simp [hlt]
      have hl' : ¬CleanMinRotation.get D.sym D.len_pos st.i st.k<CleanMinRotation.get D.sym D.len_pos st.j st.k := hl
      by_cases hi : st.i+st.k+1≤ st.j
      · have h20 : (s.get 20).val=0 := by change regVal s 20=0; rw [hd.ikFlag]; simp [show ¬ st.j<st.i+st.k+1 by omega]
        refine ⟨execBlock skipI s,8,Runs.no h12 (Runs.no h13 (Runs.no h20 (block_runs skipI s))),by decide,?_,rfl,rfl⟩
        have hn : CleanMinRotation.next D.sym D.len_pos st=⟨st.j+1,st.j,0⟩ := by simp [CleanMinRotation.next,hne,hl',hi]
        rw [hn]
        constructor <;> simp [skipI,execBlock,Instr.exec,at_put_other,at_put_same,
          hr.j,hr.size,hr.source,hr.one,hr.zero,h22,hz,get_put_other]
      · have h20 : (s.get 20).val≠0 := by change regVal s 20≠0; rw [hd.ikFlag]; simp [show st.j<st.i+st.k+1 by omega]
        refine ⟨execBlock jumpI s,8,Runs.no h12 (Runs.no h13 (Runs.yes h20 (block_runs jumpI s))),by decide,?_,rfl,rfl⟩
        have hn : CleanMinRotation.next D.sym D.len_pos st=⟨st.i+st.k+1,st.j,0⟩ := by simp [CleanMinRotation.next,hne,hl',hi]
        rw [hn]
        constructor <;> simp [jumpI,execBlock,Instr.exec,at_put_other,at_put_same,
          hr.j,hr.size,hr.source,hr.one,hr.zero,h9,hz,get_put_other]

theorem choice_preserves (r : Reg) (hr : 3≤r.val) : preserves r code := by
  have hn (k : Reg) (hk : k.val<3) : r≠k := by intro he; rw [he] at hr; omega
  simp [code,short,fullJ,fullI,jumpJ,skipJ,jumpI,skipI,block,preserves,preservesInstr,
    hn 0 (by decide),hn 1 (by decide),hn 2 (by decide)]

#print axioms choice_runs
end AssemblyP1.CleanRAMBoothChoice
