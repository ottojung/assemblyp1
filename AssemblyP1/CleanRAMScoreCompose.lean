import AssemblyP1.CleanRAMSparseLoop
import AssemblyP1.CleanRAMFinalScore
import AssemblyP1.CleanRAMRegisterFrame

/-! Compose the actual sparse scan with the signed final score.
The caller supplies the two penalty-table words in preserved registers;
the remaining driver must load these words from the shared table. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMScoreCompose
open CleanRAMMachine CleanRAMArithmetic CleanRAMSparseAccum
open CleanRAMSparseLoop CleanRAMRegisterFrame
open CleanSparseCoverageScore CleanCappedScore CleanRAMCallSites

def scoreCode : Code := .seq CleanRAMSparseAccum.code CleanRAMFinalScore.code

theorem actual_score {n L cap h m : ℕ}
    (s : State (width n L)) (cur logBase : ℕ)
    (xs : List (ℕ × ℕ)) (hn : 1≤n) (hL : 2≤L) (hc : cap≤n+L)
    (hr : Ready cur logBase 0 0 xs s)
    (hf : FlatMem s cur xs)
    (hl : LogMem (n:=n) (L:=L) (cap:=cap) s logBase (xs.map Prod.snd))
    (hcur : cur+2*xs.length<2^width n L)
    (haddr : ∀ p∈xs,logBase+p.2<2^width n L)
    (hfit : RAMScoreFits n L cap h xs)
    (h11 : regVal s 11=m) (h12 : regVal s 12=h)
    (h13 : regVal s 13=tableLookup n L cap h)
    (h14 : regVal s 14=tableLookup n L cap 2)
    (hmul : m*tableLookup n L cap h<2^width n L)
    (h6 : 6<2^width n L) (h6h : 6*h<2^width n L)
    (hmul2 : 6*h*tableLookup n L cap 2<2^width n L)
    (hpen : m*tableLookup n L cap h+6*h*tableLookup n L cap 2<2^width n L) :
    ∃ t k, Runs scoreCode s t k ∧
      CleanRAMFinalScore.readOut t=sparseScore (tableLookup n L cap) m h xs ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧ k≤24*xs.length+27 := by
  obtain ⟨u,hu,hm,hd,hmem,hbits⟩ :=
    actual_loop s cur logBase xs hn hL hc hr hf hl hcur haddr hfit
  have hreg11 : regVal u 11=m :=
    (congrArg Fin.val (run_frame hu (by simp [preserves,preservesInstr,CleanRAMSparseAccum.code,CleanRAMSparseAccum.body,CleanRAMSparseAccum.step,block] : preserves 11 CleanRAMSparseAccum.code))).trans h11
  have hreg12 : regVal u 12=h :=
    (congrArg Fin.val (run_frame hu (by simp [preserves,preservesInstr,CleanRAMSparseAccum.code,CleanRAMSparseAccum.body,CleanRAMSparseAccum.step,block] : preserves 12 CleanRAMSparseAccum.code))).trans h12
  have hreg13 : regVal u 13=tableLookup n L cap h :=
    (congrArg Fin.val (run_frame hu (by simp [preserves,preservesInstr,CleanRAMSparseAccum.code,CleanRAMSparseAccum.body,CleanRAMSparseAccum.step,block] : preserves 13 CleanRAMSparseAccum.code))).trans h13
  have hreg14 : regVal u 14=tableLookup n L cap 2 :=
    (congrArg Fin.val (run_frame hu (by simp [preserves,preservesInstr,CleanRAMSparseAccum.code,CleanRAMSparseAccum.body,CleanRAMSparseAccum.step,block] : preserves 14 CleanRAMSparseAccum.code))).trans h14
  obtain ⟨t,k,ht,hout,htmem,htbits,hk⟩ :=
    CleanRAMFinalScore.code_score u (tableLookup n L cap) m h xs
      hm hd hreg11 hreg12 hreg13 hreg14 hmul h6 h6h hmul2 hpen
  refine ⟨t,1+(24*xs.length+1)+k,Runs.seq hu ht,hout,htmem.trans hmem,htbits.trans hbits,?_⟩
  split_ifs at hk <;> omega

#print axioms actual_score
end AssemblyP1.CleanRAMScoreCompose
