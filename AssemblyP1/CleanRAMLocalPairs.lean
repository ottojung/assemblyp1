import AssemblyP1.CleanRAMLocalHistogram
import AssemblyP1.CleanRAMSparseAccum
import AssemblyP1.CleanRAMNumeric

/-! Materialize the source score pairs from the five-word local cells.
The zero-count branch is explicit, so unused classes are handled even
without a statistical success assumption. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLocalPairs
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMLocalHistogram CleanCandidateHistogram CleanCandidateLocalScore
open CleanRAMPlacement (get_of_regVal)
open CleanRAMCopy (Outside)
open CleanRAMNumeric

-- 10 source pointer, 11 destination pointer, 12 remaining, 13 one.
-- 14 two, 15 five, 16 four. Scratch 0=count, 1=address, 2=holdout.
def readInstrs : List Instr := [.load 0 10,.bin .add 1 10 16,.load 2 1]
def guardCode : Code := .branch 0 .skip (.prim (.imm 2 0))
def writeInstrs : List Instr := [.store 11 2,.bin .add 3 11 13,.store 3 0]
def advance : List Arith := [.bin .add 10 10 15,.bin .add 11 11 14,.bin .sub 12 12 13]
def body : Code := .seq (block readInstrs)
  (.seq guardCode (.seq (block writeInstrs) (block (advance.map Arith.instr))))
def code : Code := .loop 12 body

structure Ready {w : ℕ} (s : State w) (src dst left : ℕ) : Prop where
  source : regVal s 10=src
  destination : regVal s 11=dst
  count : regVal s 12=left
  one : regVal s 13=1
  two : regVal s 14=2
  five : regVal s 15=5
  four : regVal s 16=4

theorem holdout_word (c : Cell) : payloadWord c.payload ⟨3,by decide⟩=holdout c := by
  cases c with
  | mk count payload =>
    cases payload <;> rfl

theorem read_runs {w : ℕ} (s : State w) (src dst left : ℕ) (c : Cell)
    (hr : Ready s src dst left) (hs : src+5<2^w)
    (hc : c.count<2^w) (hm : CellAt s src c) :
    ∃ u,Runs (block readInstrs) s u 7 ∧
      regVal u 0=c.count ∧ u.get 2=encode w (holdout c) ∧
      Ready u src dst left ∧ u.mem=s.mem ∧ u.bits=s.bits := by
  let a := (Instr.load 0 10).exec s
  let b := (Instr.bin .add 1 10 16).exec a
  let u := (Instr.load 2 1).exec b
  have ha0 : regVal a 0=c.count := by
    change (s.mem (s.get 10)).val=_
    rw [get_of_regVal s 10 src hr.source (by omega),hm.1,encode_exact _ _ hc]
  have ha10 : regVal a 10=src := by simpa [a,Instr.exec,at_put_other] using hr.source
  have ha16 : regVal a 16=4 := by simpa [a,Instr.exec,at_put_other] using hr.four
  have hb1 : regVal b 1=src+4 := by
    change (CleanRAMArithmetic.add (a.get 10) (a.get 16)).val=_
    rw [add_exact _ _ (by change regVal a 10+regVal a 16<2^w; rw [ha10,ha16]; omega)]
    change regVal a 10+regVal a 16=_
    rw [ha10,ha16]
  have hu0 : regVal u 0=c.count := by simpa [u,b,Instr.exec,at_put_other] using ha0
  have hu2 : u.get 2=encode w (holdout c) := by
    change b.mem (b.get 1)=_
    rw [get_of_regVal b 1 (src+4) hb1 (by omega)]
    have hh := hm.2 ⟨3,by decide⟩
    rw [holdout_word] at hh
    exact hh
  have hrun : Runs (block readInstrs) s u 7 := block_runs readInstrs s
  have hp (r : Reg) (h0 : r≠0) (h1 : r≠1) (h2 : r≠2) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hrun (by simp [readInstrs,block,preserves,preservesInstr,h0,h1,h2]))
  refine ⟨u,hrun,hu0,hu2,?_,rfl,rfl⟩
  exact ⟨(hp 10 (by decide) (by decide) (by decide)).trans hr.source,
    (hp 11 (by decide) (by decide) (by decide)).trans hr.destination,
    (hp 12 (by decide) (by decide) (by decide)).trans hr.count,
    (hp 13 (by decide) (by decide) (by decide)).trans hr.one,
    (hp 14 (by decide) (by decide) (by decide)).trans hr.two,
    (hp 15 (by decide) (by decide) (by decide)).trans hr.five,
    (hp 16 (by decide) (by decide) (by decide)).trans hr.four⟩

theorem guard_runs {w : ℕ} (s : State w) (c : Cell)
    (hc : regVal s 0=c.count) (h2 : s.get 2=encode w (holdout c)) :
    ∃ t,Runs guardCode s t 2 ∧
      t.get 0=encode w (pair c).2 ∧ t.get 2=encode w (pair c).1 ∧
      (∀ r : Reg,r≠2 → t.get r=s.get r) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hfit : c.count<2^w := hc ▸ (s.get 0).isLt
  by_cases hz : c.count=0
  · let t := (Instr.imm 2 0).exec s
    refine ⟨t,Runs.no (hc.trans hz) (Runs.prim _ s),?_,?_,?_,rfl,rfl⟩
    · simp [t,Instr.exec,get_put_other,pair,hz,get_of_regVal s 0 c.count hc hfit]
    · simp [t,Instr.exec,pair,hz]
    · intro r hr
      exact get_put_other _ _ _ _ hr
  · refine ⟨s,Runs.yes (by change regVal s 0≠0; rw [hc]; exact hz) (Runs.skip s),?_,?_,
      fun _ _=>rfl,rfl,rfl⟩
    · simpa [pair,hz] using get_of_regVal s 0 c.count hc hfit
    · simpa [pair,hz] using h2

theorem write_runs {w : ℕ} (s : State w) (src dst left x y : ℕ)
    (hr : Ready s src dst left) (hd : dst+2<2^w)
    (h0 : s.get 0=encode w y) (h2 : s.get 2=encode w x) :
    ∃ t,Runs (block writeInstrs) s t 7 ∧ Ready t src dst left ∧
      t.mem (encode w dst)=encode w x ∧ t.mem (encode w (dst+1))=encode w y ∧
      (∀ a : Word w,Outside a dst 2 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let a := (Instr.store 11 2).exec s
  let b := (Instr.bin .add 3 11 13).exec a
  let t := (Instr.store 3 0).exec b
  have ham : a.mem=Function.update s.mem (encode w dst) (encode w x) := by
    change Function.update s.mem (s.get 11) (s.get 2)=_
    rw [get_of_regVal s 11 dst hr.destination (by omega),h2]
  have hb3 : regVal b 3=dst+1 := by
    change (CleanRAMArithmetic.add (s.get 11) (s.get 13)).val=_
    rw [add_exact _ _ (by change regVal s 11+regVal s 13<2^w; rw [hr.destination,hr.one]; omega)]
    change regVal s 11+regVal s 13=_
    rw [hr.destination,hr.one]
  have hb0 : b.get 0=encode w y := by
    change (a.put 3 (CleanRAMArithmetic.add (a.get 11) (a.get 13))).get 0=_
    rw [get_put_other _ _ _ _ (by decide)]
    exact h0
  have htm : t.mem=Function.update a.mem (encode w (dst+1)) (encode w y) := by
    change Function.update b.mem (b.get 3) (b.get 0)=_
    rw [get_of_regVal b 3 (dst+1) hb3 (by omega),hb0]
    rfl
  have hne : encode w dst≠encode w (dst+1) := by
    intro h
    have hh := congrArg Fin.val h
    rw [encode_exact _ _ (by omega : dst<2^w),encode_exact _ _ (by omega : dst+1<2^w)] at hh
    omega
  have hrun : Runs (block writeInstrs) s t 7 := block_runs writeInstrs s
  have hp (r : Reg) (h3 : r≠3) : regVal t r=regVal s r :=
    congrArg Fin.val (run_frame hrun (by simp [writeInstrs,block,preserves,preservesInstr,h3]))
  refine ⟨t,hrun,⟨(hp 10 (by decide)).trans hr.source,(hp 11 (by decide)).trans hr.destination,
    (hp 12 (by decide)).trans hr.count,(hp 13 (by decide)).trans hr.one,
    (hp 14 (by decide)).trans hr.two,(hp 15 (by decide)).trans hr.five,
    (hp 16 (by decide)).trans hr.four⟩,?_,?_,?_,rfl⟩
  · rw [htm,Function.update_of_ne hne,ham,Function.update_self]
  · rw [htm,Function.update_self]
  · intro q hq
    rw [htm,Function.update_of_ne,ham,Function.update_of_ne]
    · intro h
      have hh := congrArg Fin.val h
      rw [encode_exact _ _ (by omega : dst<2^w)] at hh
      unfold Outside at hq
      omega
    · intro h
      have hh := congrArg Fin.val h
      rw [encode_exact _ _ (by omega : dst+1<2^w)] at hh
      unfold Outside at hq
      omega

theorem advance_runs {w : ℕ} (s : State w) (src dst left : ℕ)
    (hr : Ready s src dst (left+1)) (hs : src+5<2^w) (hd : dst+2<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 7 ∧
      Ready t (src+5) (dst+2) left ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left<2^w := by
    have h := (s.get 12).isLt
    change regVal s 12<2^w at h
    rw [hr.count] at h
    omega
  have hsafe : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.source,
      hr.destination,hr.count,hr.one,hr.two,hr.five,hs,hd,hl]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advance s hsafe
  refine ⟨t,ht,?_,hm,hb⟩
  constructor <;> rw [hv] <;> simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
    hr.source,hr.destination,hr.count,hr.one,hr.two,hr.five,hr.four]

theorem body_runs {w : ℕ} (s : State w) (src dst left : ℕ) (c : Cell)
    (hr : Ready s src dst (left+1)) (hs : src+5<2^w) (hd : dst+2<2^w)
    (hc : c.count<2^w) (hm : CellAt s src c) :
    ∃ t,Runs body s t 26 ∧ Ready t (src+5) (dst+2) left ∧
      t.mem (encode w dst)=encode w (pair c).1 ∧
      t.mem (encode w (dst+1))=encode w (pair c).2 ∧
      (∀ a : Word w,Outside a dst 2 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu0,hu2,hur,hum,hub⟩ := read_runs s src dst (left+1) c hr hs hc hm
  obtain ⟨v,hv,hv0,hv2,hvr,hvm,hvb⟩ := guard_runs u c hu0 hu2
  have hp (r : Reg) (h : r≠2) : regVal v r=regVal u r := congrArg Fin.val (hvr r h)
  have hready : Ready v src dst (left+1) :=
    ⟨(hp 10 (by decide)).trans hur.source,(hp 11 (by decide)).trans hur.destination,
      (hp 12 (by decide)).trans hur.count,(hp 13 (by decide)).trans hur.one,
      (hp 14 (by decide)).trans hur.two,(hp 15 (by decide)).trans hur.five,
      (hp 16 (by decide)).trans hur.four⟩
  obtain ⟨a,ha,har,ha1,ha2,haf,hab⟩ :=
    write_runs v src dst (left+1) (pair c).1 (pair c).2 hready hd hv0 hv2
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs a src dst left har hs hd
  exact ⟨t,Runs.seq hu (Runs.seq hv (Runs.seq ha ht)),htr,
    by rw [htm,ha1],by rw [htm,ha2],
    fun q h=> (congrFun htm q).trans ((haf q h).trans (congrFun (hvm.trans hum) q)),
    htb.trans (hab.trans (hvb.trans hub))⟩

def ListCellsAt {w : ℕ} (s : State w) (src : ℕ) (xs : List Cell) : Prop :=
  ∀ i, ∀ hi : i<xs.length, CellAt s (src+5*i) xs[i]

theorem cell_frame {w : ℕ} (s t : State w) (src : ℕ) (c : Cell)
    (hc : CellAt s src c)
    (hf : ∀ i<5,t.mem (encode w (src+i))=s.mem (encode w (src+i))) :
    CellAt t src c := by
  constructor
  · simpa using (hf 0 (by decide)).trans hc.1
  · intro j
    have hj := j.isLt
    rw [show src+1+j.val=src+(1+j.val) by omega,hf _ (by omega)]
    simpa [Nat.add_assoc] using hc.2 j

/-- Fixed full export, including all zero cells. The source cells and
all memory outside the destination are preserved. -/
theorem loop_runs {w : ℕ} (s : State w) (src dst : ℕ) (xs : List Cell)
    (hr : Ready s src dst xs.length)
    (hs : src+5*xs.length<2^w) (hd : dst+2*xs.length<2^w)
    (hsep : src+5*xs.length ≤ dst ∨ dst+2*xs.length≤ src)
    (hcounts : ∀ c∈xs,c.count<2^w) (hm : ListCellsAt s src xs) :
    ∃ t,Runs code s t (27*xs.length+1) ∧
      Ready t (src+5*xs.length) (dst+2*xs.length) 0 ∧
      CleanRAMSparseAccum.FlatMem t dst (xs.map pair) ∧
      (∀ a : Word w,Outside a dst (2*xs.length) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  induction xs generalizing s src dst with
  | nil =>
    refine ⟨s,Runs.done hr.count,by simpa using hr,?_,fun _ _=>rfl,rfl⟩
    intro i hi
    simp at hi
  | cons c cs ih =>
    have hc : CellAt s src c := by
      have hh := hm 0 (by simp)
      exact hh
    obtain ⟨u,hu,hur,hum1,hum2,huf,hub⟩ :=
      body_runs s src dst cs.length c hr (by simp at hs; omega)
        (by simp at hd; omega) (hcounts c (by simp)) hc
    have htail : ListCellsAt u (src+5) cs := by
      intro i hi
      have hc' : CellAt s (src+5+5*i) cs[i] := by
        have hh := hm (i+1) (by simp; omega)
        change CellAt s (src+5*(i+1)) cs[i] at hh
        rw [show src+5*(i+1)=src+5+5*i by omega] at hh
        exact hh
      apply cell_frame s u _ _ hc'
      intro j hj
      apply huf
      unfold Outside
      rw [encode_exact _ _ (by simp at hs; omega)]
      simp at hsep
      omega
    obtain ⟨t,ht,htr,htm,htf,htb⟩ :=
      ih u (src+5) (dst+2) hur (by simp at hs; omega) (by simp at hd; omega)
        (by simp at hsep; omega) (by intro e he; exact hcounts e (by simp [he])) htail
    have hgo : (s.get 12).val≠0 := by change regVal s 12≠0; rw [hr.count]; simp
    refine ⟨t,?_,?_,?_,?_,htb.trans hub⟩
    · simpa [code,show 1+26+(27*cs.length+1)=27*(cs.length+1)+1 by omega] using Runs.more hgo hu ht
    · convert htr using 1 <;> simp <;> omega
    · intro i hi
      cases i with
      | zero =>
        simp only [List.map_cons,List.getElem_cons_zero,Nat.mul_zero,Nat.add_zero]
        constructor
        · rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by simp at hd; omega)]; omega)]
          exact hum1
        · rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by simp at hd; omega)]; omega)]
          exact hum2
      | succ i =>
        have hi' : i<(cs.map pair).length := by simp at hi ⊢; omega
        simpa [show dst+2*(i+1)=dst+2+2*i by omega] using htm i hi'
    · intro a ha
      exact (htf a (by unfold Outside at *; simp at ha; omega)).trans
        (huf a (by unfold Outside at *; simp at ha; omega))

/-- Export the exact list used by the sparse score. This also charges
the traversal of classes absent from the candidate. -/
theorem pairs_runs {w : ℕ} (s : State w) (src dst : ℕ) (a : Array Cell)
    (hr : Ready s src dst a.size) (hs : src+5*a.size<2^w) (hd : dst+2*a.size<2^w)
    (hsep : src+5*a.size ≤ dst ∨ dst+2*a.size≤ src)
    (hcounts : ∀ i<a.size,a[i]!.count<2^w) (hm : CellsAt s src a) :
    ∃ t,Runs code s t (27*a.size+1) ∧
      CleanRAMSparseAccum.FlatMem t dst (pairs a.size a) ∧
      (∀ q : Word w,Outside q dst (2*a.size) → t.mem q=s.mem q) ∧ t.bits=s.bits := by
  let xs := a.toList
  have hlen : xs.length=a.size := by simp [xs]
  have hc : ∀ c∈xs,c.count<2^w := by
    intro c h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
    have hi' : i<a.size := by omega
    rw [←he]
    simpa [xs,getElem!_pos a i hi'] using hcounts i hi'
  have hxs : ListCellsAt s src xs := by
    intro i hi
    have hi' : i<a.size := by omega
    simpa [xs,getElem!_pos a i hi'] using hm i hi'
  obtain ⟨t,ht,_,htm,htf,htb⟩ :=
    loop_runs s src dst xs (by rw [hlen]; exact hr)
      (by rw [hlen]; exact hs) (by rw [hlen]; exact hd)
      (by rw [hlen]; exact hsep) hc hxs
  have hpair : xs.map pair=pairs a.size a := by
    apply List.ext_getElem
    · simp [pairs,xs]
    · intro i hi hj
      simp [xs,pairs]
  exact ⟨t,by rw [←hlen]; exact ht,by rw [←hpair]; exact htm,
    by rw [←hlen]; exact htf,htb⟩

open ResearchQuestions CleanNearLengthScan CleanNearIndex CleanConcreteComposition
open CleanDictionaryMatcher CleanReadDictionary CleanNearRuntime

/-- Concrete near-score pair construction with no count-width
precondition beyond the actual source input and candidate bounds. -/
theorem actual_near_pairs_runs {n L t : ℕ}
    (s : State (width n L)) (src dst : ℕ) (D : DNAGenome)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hLn : L≤n) (hD : D∈nearList L n t x) :
    let I := indexer minStart L D
    let M := fromDictionary (CleanFixedTrie.build (sampleRecords x y z))
    let a := localCells D L I.capacity I.ids M
    Ready s src dst I.capacity →
    src+5*I.capacity<2^width n L →
    dst+2*I.capacity<2^width n L →
    (src+5*I.capacity ≤ dst ∨ dst+2*I.capacity ≤ src) →
    CellsAt s src a →
    ∃ u k,Runs code s u k ∧ k≤136*L ∧
      CleanRAMSparseAccum.FlatMem u dst (pairs I.capacity a) ∧
      (∀ b : Word (width n L),Outside b dst (2*I.capacity) → u.mem b=s.mem b) ∧
      u.bits=s.bits := by
  dsimp only
  intro hr hs hd hsep hm
  let I := indexer minStart L D
  let M := fromDictionary (CleanFixedTrie.build (sampleRecords x y z))
  let a := localCells D L I.capacity I.ids M
  have ha : a.size=I.capacity := localCells_size D L I.capacity I.ids M
  have hheight := nearList_cap L n t x D hD
  have hhalf := CleanLinearRuntime.nearRmax_le_half L n t
  have hK := indexer_cap minStart L D
  change I.capacity≤2*(D.len+L-1)+1 at hK
  have hwide : n+L+2<2^width n L :=
    widen (n:=n) (L:=L) (k:=1) (by decide)
      (by simpa using (CleanGuardWordBounds.power_bound n L hL).1)
  have hcounts : ∀ i<a.size,a[i]!.count<2^width n L := by
    intro i hi
    change ((aggregate I.capacity (items D L I.capacity I.ids M))[i]!).count<_
    rw [aggregate_count _ _ _ (by omega)]
    have hb := List.countP_le_length (p:=fun e : Item => e.1=i) (l:=items D L I.capacity I.ids M)
    rw [items_length D L I.capacity I.ids M (by omega)] at hb
    omega
  obtain ⟨u,hu,hpairs,hframe,hbits⟩ := pairs_runs s src dst a
    (by rw [ha]; exact hr) (by rw [ha]; exact hs) (by rw [ha]; exact hd)
    (by rw [ha]; exact hsep) hcounts hm
  rw [ha] at hu hpairs hframe
  exact ⟨u,_,hu,by omega,hpairs,hframe,hbits⟩

#print axioms actual_near_pairs_runs
#print axioms loop_runs
#print axioms pairs_runs
#print axioms read_runs
#print axioms guard_runs
#print axioms write_runs
#print axioms body_runs
end AssemblyP1.CleanRAMLocalPairs
