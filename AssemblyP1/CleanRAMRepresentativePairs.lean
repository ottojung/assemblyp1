import AssemblyP1.CleanRAMLocalPairs
import AssemblyP1.CleanLocalFilter

/-! Fixed indirect export of the source training pairs. The ID list may
contain repetitions. Each iteration loads one ID, then the count and
training words from the indexed five-word histogram cell. The two-word
destination layout is the one used by the prepared near evaluator. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRepresentativePairs
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMLocalHistogram CleanCandidateHistogram CleanLocalFilter
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
open CleanRAMNumeric

-- Reuse the contiguous pair writer's register layout. 17=cell base, 18=3.
def readInstrs : List Instr :=
  [.load 4 10,.bin .mul 5 4 15,.bin .add 5 17 5,
   .load 2 5,.bin .add 1 5 18,.load 0 1]
def advance : List Arith :=
  [.bin .add 10 10 13,.bin .add 11 11 14,.bin .sub 12 12 13]
def body : Code := .seq (block readInstrs)
  (.seq (block CleanRAMLocalPairs.writeInstrs) (block (advance.map Arith.instr)))
def code : Code := .loop 12 body

structure Ready {w : ℕ} (s : State w) (ptr dst left base : ℕ) : Prop where
  pairReady : CleanRAMLocalPairs.Ready s ptr dst left
  cells : regVal s 17=base
  three : regVal s 18=3

def IDsAt {w : ℕ} (s : State w) (ptr : ℕ) (xs : List ℕ) : Prop :=
  ∀ i, ∀ hi : i<xs.length, s.mem (encode w (ptr+i))=encode w xs[i]

theorem training_word (c : Cell) : payloadWord c.payload ⟨2,by decide⟩=training c := by
  cases c with
  | mk count payload => cases payload <;> rfl

theorem read_runs {w : ℕ} (s : State w) (ptr dst left base i : ℕ) (c : Cell)
    (hr : Ready s ptr dst left base) (hp : ptr<2^w)
    (hc : base+5*i+5<2^w) (hi : s.mem (encode w ptr)=encode w i)
    (hm : CellAt s (base+5*i) c) :
    ∃ u,Runs (block readInstrs) s u 13 ∧
      u.get 2=encode w (trainingPair c).1 ∧ u.get 0=encode w (trainingPair c).2 ∧
      Ready u ptr dst left base ∧ u.mem=s.mem ∧ u.bits=s.bits := by
  let a := (Instr.load 4 10).exec s
  have ha4 : regVal a 4=i := by
    change (s.mem (s.get 10)).val=_
    rw [get_of_regVal s 10 ptr hr.pairReady.source hp,hi,encode_exact _ _ (by omega)]
  have ha15 : regVal a 15=5 := by simpa [a,Instr.exec,at_put_other] using hr.pairReady.five
  let b := (Instr.bin .mul 5 4 15).exec a
  have hb5 : regVal b 5=5*i := by
    change (CleanRAMArithmetic.mul (a.get 4) (a.get 15)).val=_
    rw [mul_exact _ _ (by change regVal a 4*regVal a 15<2^w; rw [ha4,ha15]; omega)]
    change regVal a 4*regVal a 15=_
    rw [ha4,ha15]; omega
  have hb17 : regVal b 17=base := by simpa [b,a,Instr.exec,at_put_other] using hr.cells
  let c' := (Instr.bin .add 5 17 5).exec b
  have hc5 : regVal c' 5=base+5*i := by
    change (CleanRAMArithmetic.add (b.get 17) (b.get 5)).val=_
    rw [add_exact _ _ (by change regVal b 17+regVal b 5<2^w; rw [hb17,hb5]; omega)]
    change regVal b 17+regVal b 5=_
    rw [hb17,hb5]
  let e := (Instr.load 2 5).exec c'
  have he2 : e.get 2=encode w c.count := by
    change c'.mem (c'.get 5)=_
    rw [get_of_regVal c' 5 _ hc5 (by omega)]
    exact hm.1
  have he5 : regVal e 5=base+5*i := by simpa [e,Instr.exec,at_put_other] using hc5
  have he18 : regVal e 18=3 := by simpa [e,c',b,a,Instr.exec,at_put_other] using hr.three
  let f := (Instr.bin .add 1 5 18).exec e
  have hf1 : regVal f 1=base+5*i+3 := by
    change (CleanRAMArithmetic.add (e.get 5) (e.get 18)).val=_
    rw [add_exact _ _ (by change regVal e 5+regVal e 18<2^w; rw [he5,he18]; omega)]
    change regVal e 5+regVal e 18=_
    rw [he5,he18]
  let u := (Instr.load 0 1).exec f
  have hu0 : u.get 0=encode w (training c) := by
    change f.mem (f.get 1)=_
    rw [get_of_regVal f 1 _ hf1 (by omega)]
    have hh := hm.2 ⟨2,by decide⟩
    rw [training_word] at hh
    exact hh
  have hu2 : u.get 2=encode w c.count := by
    change (f.put 0 (f.mem (f.get 1))).get 2=_
    rw [get_put_other _ _ _ _ (by decide)]
    change (e.put 1 (CleanRAMArithmetic.add (e.get 5) (e.get 18))).get 2=_
    rw [get_put_other _ _ _ _ (by decide)]
    exact he2
  have hrun : Runs (block readInstrs) s u 13 := block_runs readInstrs s
  have hreg (r : Reg) (hp : preserves r (block readInstrs)) :
      regVal u r=regVal s r := congrArg Fin.val (run_frame hrun hp)
  refine ⟨u,hrun,hu2,hu0,?_,rfl,rfl⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact (hreg 10 (by simp [readInstrs,block,preserves,preservesInstr])).trans hr.pairReady.source
  · exact (hreg 11 (by simp [readInstrs,block,preserves,preservesInstr])).trans hr.pairReady.destination
  · exact (hreg 12 (by simp [readInstrs,block,preserves,preservesInstr])).trans hr.pairReady.count
  · exact (hreg 13 (by simp [readInstrs,block,preserves,preservesInstr])).trans hr.pairReady.one
  · exact (hreg 14 (by simp [readInstrs,block,preserves,preservesInstr])).trans hr.pairReady.two
  · exact (hreg 15 (by simp [readInstrs,block,preserves,preservesInstr])).trans hr.pairReady.five
  · exact (hreg 16 (by simp [readInstrs,block,preserves,preservesInstr])).trans hr.pairReady.four
  · exact (hreg 17 (by simp [readInstrs,block,preserves,preservesInstr])).trans hr.cells
  · exact (hreg 18 (by simp [readInstrs,block,preserves,preservesInstr])).trans hr.three

theorem advance_runs {w : ℕ} (s : State w) (ptr dst left base : ℕ)
    (hr : Ready s ptr dst (left+1) base)
    (hp : ptr+1<2^w) (hd : dst+2<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 7 ∧
      Ready t (ptr+1) (dst+2) left base ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 12).isLt
    change regVal s 12<2^w at h
    rw [hr.pairReady.count] at h
    omega
  have hsafe : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.pairReady.source,
      hr.pairReady.destination,hr.pairReady.count,hr.pairReady.one,hr.pairReady.two,hp,hd,hl]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advance s hsafe
  refine ⟨t,ht,⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.pairReady.source,hr.pairReady.destination,hr.pairReady.count,hr.pairReady.one,
      hr.pairReady.two,hr.pairReady.five,hr.pairReady.four,hr.cells,hr.three]

theorem body_runs {w : ℕ} (s : State w) (ptr dst left base i : ℕ) (c : Cell)
    (hr : Ready s ptr dst (left+1) base) (hp : ptr+1<2^w) (hd : dst+2<2^w)
    (hc : base+5*i+5<2^w) (hi : s.mem (encode w ptr)=encode w i)
    (hm : CellAt s (base+5*i) c) :
    ∃ t,Runs body s t 29 ∧ Ready t (ptr+1) (dst+2) left base ∧
      t.mem (encode w dst)=encode w (trainingPair c).1 ∧
      t.mem (encode w (dst+1))=encode w (trainingPair c).2 ∧
      (∀ a : Word w,Outside a dst 2 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu2,hu0,hur,hum,hub⟩ := read_runs s ptr dst (left+1) base i c hr (by omega) hc hi hm
  obtain ⟨v,hv,hvr,hv1,hv2,hvf,hvb⟩ :=
    CleanRAMLocalPairs.write_runs u ptr dst (left+1) (trainingPair c).1 (trainingPair c).2
      hur.pairReady hd hu0 hu2
  have hreg (r : Reg) (h : r≠3) : regVal v r=regVal u r :=
    congrArg Fin.val (run_frame hv (by simp [CleanRAMLocalPairs.writeInstrs,block,preserves,preservesInstr,h]))
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs v ptr dst left base
    ⟨hvr,(hreg 17 (by decide)).trans hur.cells,(hreg 18 (by decide)).trans hur.three⟩ hp hd
  exact ⟨t,Runs.seq hu (Runs.seq hv ht),htr,by rw [htm,hv1],by rw [htm,hv2],
    fun q h=> (congrFun htm q).trans ((hvf q h).trans (congrFun hum q)),htb.trans (hvb.trans hub)⟩

/-- Full indirect export, retaining the input ID list order and every
occurrence. Both source regions remain untouched. -/
theorem loop_runs {w : ℕ} (s : State w) (ptr dst base : ℕ) (xs : List ℕ)
    (a : Array Cell) (hr : Ready s ptr dst xs.length base)
    (hp : ptr+xs.length<2^w) (hd : dst+2*xs.length<2^w)
    (hc : base+5*a.size<2^w)
    (hsep1 : ptr+xs.length ≤ dst ∨ dst+2*xs.length ≤ ptr)
    (hsep2 : base+5*a.size ≤ dst ∨ dst+2*xs.length ≤ base)
    (hids : ∀ i∈xs,i<a.size) (hi : IDsAt s ptr xs) (hm : CellsAt s base a) :
    ∃ t,Runs code s t (30*xs.length+1) ∧ Ready t (ptr+xs.length) (dst+2*xs.length) 0 base ∧
      CleanRAMSparseAccum.FlatMem t dst (representativePairs a xs) ∧
      (∀ q : Word w,Outside q dst (2*xs.length) → t.mem q=s.mem q) ∧ t.bits=s.bits := by
  induction xs generalizing s ptr dst with
  | nil =>
    refine ⟨s,Runs.done hr.pairReady.count,by simpa using hr,?_,fun _ _=>rfl,rfl⟩
    intro i hi'
    simp [representativePairs] at hi'
  | cons i is ih =>
    have hiA := hids i (by simp)
    have hi0 : s.mem (encode w ptr)=encode w i := by
      have hh := hi 0 (by simp)
      exact hh
    obtain ⟨u,hu,hur,hum1,hum2,huf,hub⟩ :=
      body_runs s ptr dst is.length base i a[i]! hr (by simp at hp; omega)
        (by simp at hd; omega) (by omega) hi0 (hm i hiA)
    have hui : IDsAt u (ptr+1) is := by
      intro j hj
      have hh := hi (j+1) (by simp; omega)
      change s.mem (encode w (ptr+(j+1)))=encode w is[j] at hh
      rw [show ptr+(j+1)=ptr+1+j by omega] at hh
      rw [huf _ (by unfold Outside; rw [encode_exact _ _ (by simp at hp; omega)]; simp at hsep1; omega)]
      exact hh
    have hum : CellsAt u base a := by
      intro j hj
      apply CleanRAMLocalPairs.cell_frame s u _ _ (hm j hj)
      intro k hk
      apply huf
      unfold Outside
      rw [encode_exact _ _ (by omega)]
      simp at hsep2
      omega
    obtain ⟨t,ht,htr,htm,htf,htb⟩ :=
      ih u (ptr+1) (dst+2) hur (by simp at hp; omega) (by simp at hd; omega)
        (by simp at hsep1; omega) (by simp at hsep2; omega)
        (by intro j hj; exact hids j (by simp [hj])) hui hum
    have hgo : (s.get 12).val≠0 := by change regVal s 12≠0; rw [hr.pairReady.count]; simp
    refine ⟨t,?_,?_,?_,?_,htb.trans hub⟩
    · simpa [code,show 1+29+(30*is.length+1)=30*(is.length+1)+1 by omega] using Runs.more hgo hu ht
    · convert htr using 1 <;> simp <;> omega
    · intro j hj
      cases j with
      | zero =>
        simp only [representativePairs,List.map_cons,List.getElem_cons_zero,Nat.mul_zero,Nat.add_zero]
        constructor
        · rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by simp at hd; omega)]; omega)]
          exact hum1
        · rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by simp at hd; omega)]; omega)]
          exact hum2
      | succ j =>
        have hj' : j<(representativePairs a is).length := by simp [representativePairs] at hj ⊢; omega
        simpa [representativePairs,show dst+2*(j+1)=dst+2+2*j by omega] using htm j hj'
    · intro q hq
      exact (htf q (by unfold Outside at *; simp at hq; omega)).trans
        (huf q (by unfold Outside at *; simp at hq; omega))

open ResearchQuestions CleanNearIndex CleanNearLengthScan CleanConcreteComposition
open CleanCandidateLocalScore CleanDictionaryMatcher CleanReadDictionary CleanNearRuntime

/-- Actual representative IDs and list length are bounded even when the
candidate is rejected by the score. -/
theorem actual_near_representatives_runs {n L t : ℕ}
    (s : State (width n L)) (ptr dst base : ℕ) (D : DNAGenome)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hD : D∈nearList L n t x) :
    let I := indexer minStart L D
    let M := fromDictionary (CleanFixedTrie.build (sampleRecords x y z))
    let a := localCells D L I.capacity I.ids M
    let xs := I.representatives
    Ready s ptr dst xs.length base →
    ptr+xs.length<2^width n L →
    dst+2*xs.length<2^width n L →
    base+5*I.capacity<2^width n L →
    (ptr+xs.length ≤ dst ∨ dst+2*xs.length ≤ ptr) →
    (base+5*I.capacity ≤ dst ∨ dst+2*xs.length ≤ base) →
    IDsAt s ptr xs → CellsAt s base a →
    ∃ u k,Runs code s u k ∧ k≤61*L ∧
      CleanRAMSparseAccum.FlatMem u dst (representativePairs a xs) ∧
      (∀ q : Word (width n L),Outside q dst (2*xs.length) → u.mem q=s.mem q) ∧
      u.bits=s.bits := by
  dsimp only
  intro hr hp hd hc hsep1 hsep2 hi hm
  let I := indexer minStart L D
  let M := fromDictionary (CleanFixedTrie.build (sampleRecords x y z))
  let a := localCells D L I.capacity I.ids M
  let xs := I.representatives
  have ha : a.size=I.capacity := localCells_size D L I.capacity I.ids M
  have hheight := nearList_cap L n t x D hD
  have hhalf := CleanLinearRuntime.nearRmax_le_half L n t
  have hlen : xs.length≤D.len := indexer_rep_length minStart L D
  have hvalid : IndexValid L D I := indexer_valid minStart minStart_valid
    CleanSuffixRedirectMembership.suffixValid L D hL (nearList_length_gt L n t x D hD).le
  have hids : ∀ i∈xs,i<a.size := by
    intro i hi'
    obtain ⟨r,he,_⟩ := (hvalid.2 i).mp hi'
    rw [ha,←he]
    exact (I.ids r).isLt
  obtain ⟨u,hu,_,hpairs,hframe,hbits⟩ :=
    loop_runs s ptr dst base xs a hr hp hd (by rw [ha]; exact hc) hsep1
      (by rw [ha]; exact hsep2) hids hi hm
  exact ⟨u,_,hu,by omega,hpairs,hframe,hbits⟩

#print axioms actual_near_representatives_runs
#print axioms loop_runs
#print axioms read_runs
#print axioms advance_runs
#print axioms body_runs
end AssemblyP1.CleanRAMRepresentativePairs
