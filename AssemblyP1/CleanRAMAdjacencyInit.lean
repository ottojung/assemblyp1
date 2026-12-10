import AssemblyP1.CleanRAMAdjacencySource

/-! Initialize one direction's bucket array in arbitrary scratch and
scan the actual arc endpoints. The count of allocated words is computed
by the program from the vertex count. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMAdjacencyInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMAdjacencyRows CleanRAMAdjacencyStep CleanRAMAdjacencyLoop CleanRAMAdjacencySource
open CleanRAMArcLoop CleanObservedGraph CleanDenseAdjacency
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def setup : List Arith :=
  [.imm 0 0,.bin .add 1 20 0,.imm 0 1,.bin .add 2 21 0,
   .imm 0 5,.bin .mul 2 2 0,.imm 22 1]
def initCode : Code := .seq (block (setup.map Arith.instr)) CleanRAMOutput.fillCode
def code (incoming : Bool) : Code := .seq initCode (CleanRAMAdjacencyLoop.code (offset incoming))

theorem init_runs (s : State w) (src base K E : ℕ)
    (h24 : regVal s 24=src) (h20 : regVal s 20=base)
    (h21 : regVal s 21=K) (h27 : regVal s 27=E)
    (hf : base+5*(K+1)<2^w) :
    ∃ t,Runs initCode s t (40*(K+1)+23) ∧ Ready t src base 0 E ∧
      (∀ i<5*(K+1),t.mem (encode w (base+i))=encode w 0) ∧
      (∀ p,Outside p base (5*(K+1)) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h20,h21,
      show 0<2^w by omega,show 1<2^w by omega,show 5<2^w by omega,
      show base<2^w by omega,show K+1<2^w by omega,show (K+1)*5<2^w by omega]
  obtain ⟨u,hu,hureg,hum,hub⟩ := block_refines setup s hs
  have hu1 : regVal u 1=base := by rw [hureg]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h20]
  have hu2 : regVal u 2=5*(K+1) := by rw [hureg]; simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h21,Nat.mul_comm]
  let v := execBlock CleanRAMOutput.fillInit u
  obtain ⟨t,ht,hzero,htf,htb⟩ := CleanRAMOutput.fill_loop_runs v base (5*(K+1))
    (CleanRAMOutput.fill_init u base _ (by omega) hu1 hu2) hf
  have hfill : Runs CleanRAMOutput.fillCode u t (40*(K+1)+7) := by
    simpa [CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,show 1+5+(8*(5*(K+1))+1)=40*(K+1)+7 by omega]
      using Runs.seq (block_runs CleanRAMOutput.fillInit u) ht
  have hrun : Runs initCode s t (40*(K+1)+23) := by
    simpa [initCode,setup,show 1+15+(40*(K+1)+7)=40*(K+1)+23 by omega] using Runs.seq hu hfill
  have hreg (r : Reg) (hr : r∈[(20 : Reg),22,24,27]) : regVal t r=regVal u r := by
    apply congrArg Fin.val
    apply run_frame hfill
    apply CleanSuffixRAMInit.fill_preserves
    all_goals simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> decide
  refine ⟨t,hrun,⟨?_,?_,?_,?_⟩,hzero,?_,htb.trans hub⟩
  · rw [hreg 24 (by decide),hureg]
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h24]
  · rw [hreg 20 (by decide),hureg]
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h20]
  · rw [hreg 22 (by decide),hureg]
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval]
  · rw [hreg 27 (by decide),hureg]
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h27]
  · intro p hp
    rw [htf p hp]
    exact congrFun hum p

theorem arcs_before (s t : State w) (lo hi src base len : ℕ) (es : List (Arc L K))
    (h : ArcListAt s lo hi src es) (hs : src+7*es.length≤ base) (hh : hi≤ base)
    (hf : base<2^w) (hmem : ∀ p,Outside p base len → t.mem p=s.mem p) :
    ArcListAt t lo hi src es := by
  induction es generalizing src with
  | nil => trivial
  | cons e es ih =>
    simp only [List.length_cons] at hs
    refine ⟨?_,ih (src+7) h.2 (by omega)⟩
    apply arc_frame s t lo hi src e h.1
    · intro i hi'
      apply hmem
      left
      rw [encode_exact _ _ (by omega)]
      omega
    · intro i _ hi'
      apply hmem
      left
      rw [encode_exact _ _ (by omega)]
      omega

theorem direction_runs (s : State w) (src base lo hi : ℕ) (a : Array (Arc L K))
    (incoming : Bool)
    (h24 : regVal s 24=src) (h20 : regVal s 20=base)
    (h21 : regVal s 21=K) (h27 : regVal s 27=a.size)
    (ha : ArcListAt s lo hi src a.toList)
    (hbounded : ∀ v : Fin K,(row (rows (fun i : Fin a.size=>endpoint incoming a[i])) v).length ≤ 4)
    (hsep : src+7*a.size≤ base) (hread : hi≤ base)
    (hf : base+5*(K+1)<2^w) (hE : a.size+1<2^w) :
    ∃ t k,Runs (code incoming) s t k ∧ k≤44*a.size+40*(K+1)+25 ∧
      Ready t (src+7*a.size) base a.size 0 ∧
      RowsAt t base (rows (fun i : Fin a.size=>endpoint incoming a[i])) ∧
      ArcListAt t lo hi src a.toList ∧
      (∀ p,Outside p base (5*(K+1)) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hz,huf,hub⟩ := init_runs s src base K a.size h24 h20 h21 h27 hf
  have hua := arcs_before s u lo hi src base (5*(K+1)) a.toList ha
    (by simpa using hsep) hread (by omega) huf
  let f := fun i : Fin a.size=>endpoint incoming a[i]
  have hbound := source_bounded f hbounded
  have hwords := arc_words u lo hi src a hua incoming
  have hsize : (Array.replicate (K+1) ([] : List (Fin a.size))).size=K+1 := by simp
  obtain ⟨t,k,ht,hk,htr,hta,htf,htb⟩ :=
    CleanRAMAdjacencyLoop.loop_runs u src base (offset incoming) 0 (fun i=>(f i).val)
      (Array.replicate (K+1) []) (List.finRange a.size)
      (by simpa using hur) (rows_zero u base _ hz) hbound
      (by intro i _; rw [hsize]; have := (f i).isLt; omega)
      hwords (seq_finRange _) (by cases incoming <;> decide) (by simpa using hsep)
      (by rwa [hsize]) (by simpa using hE)
  have hframe (p : Word w) (hp : Outside p base (5*(K+1))) : t.mem p=s.mem p :=
    (htf p (by rwa [hsize])).trans (huf p hp)
  refine ⟨t,1+(40*(K+1)+23)+k,Runs.seq hu ht,?_,?_,hta,?_,hframe,htb.trans hub⟩
  · simp only [List.length_finRange] at hk
    omega
  · simpa using htr
  · exact arcs_before s t lo hi src base (5*(K+1)) a.toList ha
      (by simpa using hsep) hread (by omega) hframe

#print axioms direction_runs
end AssemblyP1.CleanRAMAdjacencyInit
