import AssemblyP1.CleanRAMGraphCompactLoop

/-! Refine the actual source edge list from the support-cell table.
The supplied scratch addresses and table size are machine registers;
all scanning and output lengths are computed by fixed code. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphCompact
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphCells CleanRAMGraphCompactEmit CleanRAMGraphCompactLoop
open CleanFixedTrie CleanObservedIndex CleanIndexedOverwrite ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L : ℕ}

theorem input_of_get (s : State w) (lo hi src : ℕ) (xs : List (Option (E L)))
    (h : ∀ j (hj : j< xs.length),CellAt s lo hi (src+4*j) xs[j]) :
    InputCells s lo hi src xs := by
  induction xs generalizing src with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨?_,?_⟩
    · have hh := h 0 (by simp)
      change CellAt s lo hi (src+4*0) p at hh
      simpa using hh
    · apply ih
      intro j hj
      have hh := h (j+1) (by simp; omega)
      simpa [show src+4*(j+1)=src+4+4*j by omega] using hh

theorem indexed_of_get (i : ℕ) (xs : List (Option (E L)))
    (h : ∀ j (hj : j< xs.length) q,xs[j]=some q → q.2.id=i+j) :
    Indexed i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨?_,?_⟩
    · intro q hq
      simpa using h 0 (by simp) q hq
    · apply ih
      intro j hj q hq
      have hh := h (j+1) (by simp; omega) q hq
      omega

theorem input_of_cells (s : State w) (lo hi src : ℕ) (a : Array (Option (E L)))
    (hc : CellsAt s lo hi src a) :
    InputCells s lo hi src a.toList := by
  apply input_of_get
  intro j hj
  have ha : j< a.size := by simpa using hj
  rw [Array.getElem_toList]
  simpa only [getElem!_pos a j ha] using hc j ha

theorem indexed_source {A : ℕ} (d : Dictionary) (hd : d.Valid) (x : Fin A → DNARead L) :
    Indexed 0 (edgeCells d x).toList := by
  apply indexed_of_get
  intro j hj q hq
  have hsize : (edgeCells d x).size=d.next := by simp [edgeCells]
  have ha : j< (edgeCells d x).size := by simpa using hj
  have hk : j< d.next := by omega
  rw [Array.getElem_toList] at hq
  have hq' : (edgeCells d x)[j]! = some q := by rw [getElem!_pos (edgeCells d x) j ha]; exact hq
  obtain ⟨u,e⟩ := q
  obtain ⟨_,_,he⟩ := (edgeCells_at d hd x j hk u e).mp hq'
  simpa using he.symm

def setup : List Instr := [.mov 23 25,.mov 26 28,.imm 25 0,.imm 28 0]
def code : Code := .seq (block setup) CleanRAMGraphCompactLoop.code

theorem compact_runs {A : ℕ} (s : State w) (src dst lo hi : ℕ)
    (d : Dictionary) (hd : d.Valid) (x : Fin A → DNARead L)
    (h25 : regVal s 25=src) (h24 : regVal s 24=dst) (h28 : regVal s 28=d.next)
    (hc : CellsAt s lo hi src (edgeCells d x))
    (hs : src+4*d.next≤ dst) (hf : dst+5*d.next<2^w)
    (hinput : hi≤ dst) (hw : 4<2^w) :
    ∃ t k,Runs code s t k ∧ k≤87*d.next+11 ∧
      regVal t 24=dst+5*(edges d x).length ∧ regVal t 28=(edges d x).length ∧
      EdgeListAt t lo hi dst (edges d x) ∧
      (∀ p,Outside p dst (5*(edges d x).length) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  let a := edgeCells d x
  have hsize : a.toList.length=d.next := by simp [a,edgeCells]
  let u := execBlock setup s
  have hu : Runs (block setup) s u 9 := block_runs _ _
  have hur : Ready u src dst 0 a.toList.length 0 := by
    refine ⟨h25,h24,encode_exact _ _ (by omega),?_,encode_exact _ _ (by omega)⟩
    rw [hsize]; exact h28
  have huc : InputCells u lo hi src a.toList := by
    apply input_frame s u lo hi src a.toList (input_of_cells s lo hi src a hc) <;> intros <;> rfl
  obtain ⟨t,k,ht,hk,htr,hedges,hframe,hbits⟩ :=
    CleanRAMGraphCompactLoop.loop_runs u src dst 0 0 lo hi a.toList hur
      huc (indexed_source d hd x)
      (by rwa [hsize]) (by rwa [hsize]) hinput (by rw [hsize]; omega)
      (by rw [hsize]; omega) hw
  refine ⟨t,1+9+k,Runs.seq hu ht,by omega,htr.dest,?_,hedges,?_,hbits⟩
  · simpa [a,edges] using htr.emittedReg
  · exact hframe

#print axioms compact_runs
end AssemblyP1.CleanRAMGraphCompact
