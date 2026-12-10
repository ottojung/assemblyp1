import AssemblyP1.CleanRAMAnchor
import AssemblyP1.CleanRAMNearFramed

/-! Recover the near calling convention from the fixed low header.
The anchor ID was obtained by the actual trie lookup. Only the four
shared header words are written; the entire large state is preserved. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMOuterNearInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMOuterHeader CleanRAMOuterLayout CleanRAMLargeControlMem CleanRAMSpill
open CleanRAMNearCandidateInit CleanRAMNearCandidatePrep CleanRAMNearWinner CleanRAMSelection
open CleanRAMNearRegion CleanRAMLowHeader CleanRAMCopy
open CleanFixedTrie ResearchQuestions
variable {n L : ℕ}

def arithmetic : List Arith :=
  [.imm 0 1,.bin .add 0 13 0,.bin .mul 0 20 0,.imm 1 1,.bin .add 0 0 1,
   .imm 1 11,.bin .mul 10 0 1,.bin .add 10 7 10,
   .imm 1 7,.bin .mul 12 0 1,.bin .add 12 7 12,
   .imm 1 16,.bin .add 8 8 1,.imm 1 32,.bin .sub 31 11 1,
   .imm 22 32,.imm 26 0]
def code : Code := .seq (.prim (.mov 9 6))
  (.seq (load 1 [20,13,21])
    (.seq (restoreCode 5 [7])
      (.seq (restoreCode 10 [8,11])
        (.seq (block (arithmetic.map Arith.instr)) (saveCode 20 [10,12,8,9])))))

theorem init_runs (s : State (width n L)) (confidence root alloc dn aid : ℕ)
    (hL : 2≤L) (hn : 64*L≤n) (ht : confidence≤n+5)
    (hh : Header s n L confidence) (hd : ValuesAt s 0 4 [root,alloc,dn])
    (ha : alloc+16*CleanRAMMatcherShifted.capacity n L≤descriptor n L)
    (h6 : regVal s 6=aid+1) :
    let base := nearBase n L
    let row := alloc+11*CleanRAMMatcherShifted.capacity n L
    let term := alloc+7*CleanRAMMatcherShifted.capacity n L
    let logs := descriptor n L+16
    ∃ t,Runs code s t 127 ∧
      regVal t 13=L ∧ regVal t 20=n ∧ regVal t 21=confidence ∧
      regVal t 22=32 ∧ regVal t 11=base ∧
      SharedAt t base row term logs aid ∧ WinnerAt t (winnerBase base L) none ∧
      (∀ x : Word (width n L),x.val<header base → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  let base := nearBase n L
  let row := alloc+11*CleanRAMMatcherShifted.capacity n L
  let term := alloc+7*CleanRAMMatcherShifted.capacity n L
  let logs := descriptor n L+16
  have hf := limit_fit n L hL hn
  have hdesc : descriptor n L<2^width n L := by unfold descriptor limit nearBase at *; omega
  have hbase : base+166*L+96<2^width n L := hf
  have hNL : n≤n*L := by nlinarith
  have hLL : L≤n*L := by nlinarith
  have hrow : row<2^width n L := by unfold row; omega
  have hterm : term<2^width n L := by unfold term; omega
  have hlogs : logs<2^width n L := by unfold logs descriptor at *; unfold base nearBase at hbase; omega
  have h32 : 32≤base := by unfold base nearBase; omega
  have hnfit : n+5<2^width n L := by unfold base nearBase at hbase; omega
  let a := (Instr.mov 9 6).exec s
  have ham : a.mem=s.mem := rfl
  have ha9 : regVal a 9=aid+1 := h6
  obtain ⟨b,hb,hbr,hbm,hbb,hb31,hbf⟩ :=
    CleanRAMLowHeader.load_runs a 1 [20,13,21] [n,L,confidence] (by simp; omega)
      (by decide) (by decide) rfl
      (by intro v hv; simp at hv; rcases hv with he|he|he <;> rw [he] <;> omega) (by intro i; rw [ham]; exact hh.dims i)
  have hbd : ValuesAt b 0 5 [alloc] := by
    intro i
    have he : i.val=0 := by have hi : i.val<1 := i.isLt; omega
    rw [hbm,ham]
    simpa [he] using value_at s 0 4 _ hd 1 (by simp)
  obtain ⟨c,hc,hcr,hcm,hcb,hcf⟩ := CleanRAMLargeControlMem.load_runs b 0 5 [7] [alloc] hb31
    (by simp; omega) (by decide) (by decide) rfl (by simp; omega) hbd
  have hc31 := (hcf 31 (by decide) (by decide)).trans hb31
  have hcl : ValuesAt c 0 10 [descriptor n L,base] := by
    intro i
    have hi : i.val<2 := i.isLt
    rw [hcm,hbm,ham]
    have h := hh.layout ⟨i.val,by simp; omega⟩
    have he : i.val=0 ∨ i.val=1 := by omega
    rcases he with he|he <;> simpa [he,base] using h
  obtain ⟨q,hq,hqr,hqm,hqb,hqf⟩ :=
    CleanRAMLargeControlMem.load_runs c 0 10 [8,11] [descriptor n L,base] hc31
      (by simp; omega) (by decide) (by decide) rfl (by simp; omega) hcl
  change [regVal b 20,regVal b 13,regVal b 21]=_ at hbr
  change [regVal c 7]=_ at hcr
  change [regVal q 8,regVal q 11]=_ at hqr
  simp only [List.cons.injEq,and_true] at hbr hcr hqr
  have hpres (r : Reg) (h30 : r≠30) (h7 : r≠7) (h8 : r≠8) (h11 : r≠11) :
      regVal q r=regVal b r :=
    (hqf r h30 (by simp [h8,h11])).trans (hcf r h30 (by simp [h7]))
  have hq20 := (hpres 20 (by decide) (by decide) (by decide) (by decide)).trans hbr.1
  have hq13 := (hpres 13 (by decide) (by decide) (by decide) (by decide)).trans hbr.2.1
  have hq21 := (hpres 21 (by decide) (by decide) (by decide) (by decide)).trans hbr.2.2
  have hq9 := (hpres 9 (by decide) (by decide) (by decide) (by decide)).trans
    ((hbf 9 (by decide) (by decide) (by decide)).trans ha9)
  have hq7 := (hqf 7 (by decide) (by decide)).trans hcr
  have hcap : n*(L+1)+1=CleanRAMMatcherShifted.capacity n L := rfl
  have hcfit : 16*(n*(L+1)+1)+alloc<2^width n L := by rw [hcap]; omega
  have hsafe : Safe (width n L) arithmetic (regVal q) := by
    simp [arithmetic,Safe,Arith.result,Arith.update,Arith.dst,natEval,hq13,hq20,hq7,hqr.1,hqr.2,
      show 1<2^width n L by omega,show L+1<2^width n L by omega,
      show n*(L+1)<2^width n L by omega,show n*(L+1)+1<2^width n L by omega,
      show 11<2^width n L by omega,show (n*(L+1)+1)*11<2^width n L by omega,
      show alloc+(n*(L+1)+1)*11<2^width n L by omega,
      show 7<2^width n L by omega,show (n*(L+1)+1)*7<2^width n L by omega,
      show alloc+(n*(L+1)+1)*7<2^width n L by omega,
      show 16<2^width n L by omega,show descriptor n L+16<2^width n L by exact hlogs,
      show 32<2^width n L by omega,show base-32<2^width n L by omega,
      show 0<2^width n L by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines arithmetic q hsafe
  have hu31 : regVal u 31=header base := by rw [hur]; simp [arithmetic,calculate,Arith.result,Arith.update,Arith.dst,natEval,hqr.2,header]
  have hv : RegValues u [10,12,8,9] [row,term,logs,aid+1] := by
    change [regVal u 10,regVal u 12,regVal u 8,regVal u 9]=_
    rw [hur]
    simp [arithmetic,calculate,Arith.result,Arith.update,Arith.dst,natEval,hq13,hq20,hq7,hqr.1,hq9,row,term,logs,CleanRAMMatcherShifted.capacity,Nat.mul_comm]
  obtain ⟨t,ht,htv,htf,htb,htr⟩ := store_runs u (header base) 20 [10,12,8,9] [row,term,logs,aid+1] hu31
    (by simp [header]; omega) (by decide) hv
  have hmem : u.mem=s.mem := hum.trans (hqm.trans (hcm.trans hbm))
  have hregs (r : Reg) (hr : r≠30) : regVal t r=calculate arithmetic (regVal q) r := (htr r hr).trans (congrFun hur r)
  refine ⟨t,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_⟩,?_,htb.trans (hub.trans (hqb.trans (hcb.trans hbb)))⟩
  · exact Runs.seq (Runs.prim _ _) (Runs.seq hb (Runs.seq hc (Runs.seq hq (Runs.seq hu ht))))
  · rw [hregs 13 (by decide)]; simp [arithmetic,calculate,Arith.update,Arith.dst,hq13]
  · rw [hregs 20 (by decide)]; simp [arithmetic,calculate,Arith.update,Arith.dst,hq20]
  · rw [hregs 21 (by decide)]; simp [arithmetic,calculate,Arith.update,Arith.dst,hq21]
  · rw [hregs 22 (by decide)]; simp [arithmetic,calculate,Arith.update,Arith.dst,Arith.result]
  · rw [hregs 11 (by decide)]; simp [arithmetic,calculate,Arith.update,Arith.dst,hqr.2,base]
  · have h := value_at t (header base) 20 _ htv 0 (by simp)
    simpa [header,show base-32+20=base-12 by omega] using h
  · have h := value_at t (header base) 20 _ htv 1 (by simp)
    simpa [header,show base-32+20+1=base-11 by omega] using h
  · have h := value_at t (header base) 20 _ htv 2 (by simp)
    simpa [header,show base-32+20+2=base-10 by omega] using h
  · have h := value_at t (header base) 20 _ htv 3 (by simp)
    simpa [header,show base-32+20+3=base-9 by omega] using h
  · have hz : regVal t 26=0 := by rw [hregs 26 (by decide)]; simp [arithmetic,calculate,Arith.update,Arith.dst,Arith.result]
    simp [incumbent,candidateAt,summary,hz]
  · intro D z hz; exact nomatch hz
  · intro x hx
    change x.val<header base at hx
    exact (htf x (Or.inl (by omega))).trans (congrFun hmem x)

#print axioms init_runs
end AssemblyP1.CleanRAMOuterNearInit
