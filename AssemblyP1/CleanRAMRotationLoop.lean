import AssemblyP1.CleanRAMRotationCanonical
import AssemblyP1.CleanRAMRotationCompare

/-! Linear scan of successive input rows. Each row gets a Booth
canonical start, followed by a read-only modular comparison. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRotationLoop
open ResearchQuestions CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement CleanRAMRotationCanonical CleanMinRotation
variable {w L : ℕ}

structure Ready (s : State w) (src a left : ℕ) (ok : Bool) (L : ℕ) : Prop where
  ptr : regVal s 31=src
  anchor : regVal s 23=a
  count : regVal s 25=left
  size : regVal s 26=L
  length : regVal s 28=L
  flag : regVal s 27=ok.toNat

def prep : List Instr := [.imm 0 0,.mov 2 26]
def advance : List Arith := [.bin .add 31 31 26,.imm 5 1,.bin .sub 25 25 5]
def body : Code := .seq CleanRAMBooth.code
  (.seq (block prep) (.seq CleanRAMRotationCompare.code (block (advance.map Arith.instr))))
def code : Code := .loop 25 body

theorem compare_preserves (r : Reg) (h : r∈[23,25,26,28,30,31]) :
    preserves r CleanRAMRotationCompare.code := by
  simp at h
  rcases h with h|h|h|h|h|h <;> subst r <;>
    simp [CleanRAMRotationCompare.code,CleanRAMRotationCompare.body,CleanRAMRotationCompare.addresses,
      CleanRAMRotationCompare.reads,CleanRAMRotationCompare.update,block,preserves,preservesInstr,Arith.instr]

theorem body_runs (s : State w) (src left : ℕ) (ok : Bool) (u v : DNARead L)
    (hL : 0<L) (hw : 4*L+4<2^w) (hf : src+L<2^w)
    (hu : ReadAt s 0 u) (hv : ReadAt s src v)
    (hr : Ready s src (boothMin u hL) (left+1) ok L) :
    ∃ t k,Runs body s t k ∧ k≤246*L+44 ∧
      Ready t (src+L) (boothMin u hL) left (ok && decide (canonical hL u=canonical hL v)) L ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let D : DNAGenome := CleanFullLength.readGenome hL v
  obtain ⟨a,j,ha,hj,ha17,ham,hab⟩ := CleanRAMBooth.booth_runs s D src hr.length hr.ptr hw hf hv
  change j≤216*L+28 at hj
  have har (r : Reg) (h : 23≤r.val) : regVal a r=regVal s r :=
    congrArg Fin.val (run_frame ha (CleanRAMBooth.booth_preserves r h))
  let b := execBlock prep a
  have hbRun : Runs (block prep) a b 5 := block_runs prep a
  have hbr (r : Reg) (h0 : r≠0) (h2 : r≠2) : regVal b r=regVal a r :=
    congrArg Fin.val (run_frame hbRun (by simp [prep,block,preserves,preservesInstr,h0,h2]))
  have hb26 := (hbr 26 (by decide) (by decide)).trans ((har 26 (by decide)).trans hr.size)
  have hbc : CleanRAMRotationCompare.Ready b src (boothMin u hL) (boothMin v hL) 0 L ok L := by
    refine ⟨(hbr 31 (by decide) (by decide)).trans ((har 31 (by decide)).trans hr.ptr),
      hb26,(hbr 23 (by decide) (by decide)).trans ((har 23 (by decide)).trans hr.anchor),
      (hbr 17 (by decide) (by decide)).trans ha17,?_,?_,
      (hbr 27 (by decide) (by decide)).trans ((har 27 (by decide)).trans hr.flag)⟩
    · change (encode w 0).val=0
      exact encode_exact _ _ (by omega)
    · change regVal a 26=L
      exact (har 26 (by decide)).trans hr.size
  have hbm : b.mem=s.mem := ham
  obtain ⟨c,l,hc,hl,hcf,hcm,hcb⟩ := CleanRAMRotationCompare.loop_runs b src
    (boothMin u hL) (boothMin v hL) 0 L ok u v hL (booth_lt u hL) (booth_lt v hL)
    (by omega) hw hf (by intro i; rw [hbm]; exact hu i) (by intro i; rw [hbm]; exact hv i) hbc
  have hce (r : Reg) (h : r∈[23,25,26,28,30,31]) : regVal c r=regVal s r := by
    have h1 : 23≤r.val := by simp at h; rcases h with h|h|h|h|h|h <;> subst r <;> decide
    have h0 : r≠0 := by intro he; rw [he] at h1; contradiction
    have h2 : r≠2 := by intro he; rw [he] at h1; contradiction
    exact (congrArg Fin.val (run_frame hc (compare_preserves r h))).trans ((hbr r h0 h2).trans (har r h1))
  have hc31 := (hce 31 (by simp)).trans hr.ptr
  have hc25 := (hce 25 (by simp)).trans hr.count
  have hc26 := (hce 26 (by simp)).trans hr.size
  have hleft : left<2^w := by have hh := (s.get 25).isLt; change regVal s 25<2^w at hh; rw [hr.count] at hh; omega
  have hs : Safe w advance (regVal c) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hc31,hc25,hc26,hf,hleft,show 1<2^w by omega]
  obtain ⟨t,ht,htv,htm,htb⟩ := block_refines advance c hs
  have he : (∀ j<L,get u hL (boothMin u hL) (0+j)=get v hL (boothMin v hL) (0+j)) ↔
      canonical hL u=canonical hL v := by
    constructor
    · intro h
      apply List.ext_getElem
      · simp [canonical,rotWord_length]
      · intro i hi hj
        unfold canonical at hi hj ⊢
        rw [rotWord_length] at hi
        rw [rotWord_getElem _ _ _ _ hi,rotWord_getElem _ _ _ _ hi]
        simpa using h i hi
    · intro h i hi
      have hh := congrArg (fun xs : List DNA=>xs[i]!) h
      unfold canonical at hh
      rw [getElem!_pos _ _ (by rw [rotWord_length]; exact hi),
        getElem!_pos _ _ (by rw [rotWord_length]; exact hi),
        rotWord_getElem _ _ _ _ hi,rotWord_getElem _ _ _ _ hi] at hh
      simpa using hh
  refine ⟨t,1+j+(1+5+(1+l+7)),Runs.seq ha (Runs.seq hbRun (Runs.seq hc ht)),by omega,⟨?_,?_,?_,?_,?_,?_⟩,
    htm.trans (hcm.trans hbm),htb.trans (hcb.trans hab)⟩
  · rw [htv]; simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hc31,hc26]
  · rw [htv]; simp [advance,calculate,Arith.update,Arith.dst]; exact (hce 23 (by simp)).trans hr.anchor
  · rw [htv]; simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hc25]
  · rw [htv]; simp [advance,calculate,Arith.update,Arith.dst,hc26]
  · rw [htv]; simp [advance,calculate,Arith.update,Arith.dst]; exact (hce 28 (by simp)).trans hr.length
  · rw [htv]; simp [advance,calculate,Arith.update,Arith.dst]
    rw [hcf]
    simp only [he]
    cases ok <;> by_cases h : canonical hL u=canonical hL v <;> simp [h]

theorem loop_runs (s : State w) (src m : ℕ) (ok : Bool) (u : DNARead L)
    (r : Fin m → DNARead L) (hL : 0<L) (hw : 4*L+4<2^w)
    (hf : src+m*L<2^w) (hu : ReadAt s 0 u)
    (hr : ∀ i,ReadAt s (src+i.val*L) (r i))
    (hs : Ready s src (boothMin u hL) m ok L) :
    ∃ t k,Runs code s t k ∧ k≤(246*L+45)*m+1 ∧
      regVal t 27=(if ok=true ∧ ∀ i,canonical hL u=canonical hL (r i) then 1 else 0) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  induction m generalizing s src ok with
  | zero =>
    refine ⟨s,1,Runs.done hs.count,by simp,?_,rfl,rfl⟩
    cases ok <;> simp [hs.flag]
  | succ m ih =>
    let v := r 0
    have hfit : src+L+m*L<2^w := by rw [Nat.succ_mul] at hf; omega
    obtain ⟨a,j,ha,hj,har,ham,hab⟩ := body_runs s src m ok u v hL hw (by omega) hu (by simpa using hr 0) hs
    let ok' := ok && decide (canonical hL u=canonical hL v)
    obtain ⟨t,k,ht,hk,hflag,htm,htb⟩ := ih a (src+L) ok' (fun i=>r i.succ) hfit
      (by intro i; rw [ham]; exact hu i) (by
        intro i q
        rw [ham,show src+L+i.val*L=src+i.succ.val*L by simp [Nat.succ_mul]; omega]
        exact hr i.succ q) har
    have hg : (s.get 25).val≠0 := by change regVal s 25≠0; rw [hs.count]; omega
    refine ⟨t,1+j+k,Runs.more hg ha ht,?_,?_,htm.trans ham,htb.trans hab⟩
    · rw [Nat.mul_succ]; omega
    · rw [hflag]
      have he : (ok'=true ∧ ∀ i : Fin m,canonical hL u=canonical hL (r i.succ)) ↔
          ok=true ∧ ∀ i,canonical hL u=canonical hL (r i) := by
        simp only [ok',Bool.and_eq_true,decide_eq_true_eq]
        constructor
        · rintro ⟨⟨ho,h0⟩,ht⟩
          refine ⟨ho,?_⟩
          intro i
          exact Fin.cases h0 ht i
        · rintro ⟨ho,ht⟩
          exact ⟨⟨ho,ht 0⟩,fun i=>ht i.succ⟩
      by_cases hh : ok'=true ∧ ∀ i : Fin m,canonical hL u=canonical hL (r i.succ)
      · rw [ite_eq_left hh,ite_eq_left (he.mp hh)]
      · rw [ite_eq_right hh,ite_eq_right (fun h=>hh (he.mpr h))]

#print axioms loop_runs
end AssemblyP1.CleanRAMRotationLoop
