import AssemblyP1.CleanRAMDictionaryInput

/-! Actual dictionary entry on the standard input layout. The initial
trie address is calculated from n and L, not supplied by an oracle.
The zero-address sentinel lies outside the trie allocation interval. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMDictionaryShifted
open ResearchQuestions CleanExplicitOutput CleanFullEstimator CleanTripleSplit
open CleanFixedTrie CleanReadDictionary
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMInput CleanRAMDictionaryInput CleanRAMDictionaryBlock CleanRAMDictionaryInit
open CleanRAMCopy (Outside)

def entrySetup : List Arith :=
  [.bin .mul 16 30 26,.imm 17 33,.bin .add 16 16 17,.imm 24 32]

def code : Code := .seq (block (entrySetup.map Arith.instr)) CleanRAMDictionaryInit.code

theorem space_fit (n L : ℕ) (hL : 2≤L) :
    n*L+33+8+8*(n*L)<2^width n L := by
  have h := filter_bound_fit n L hL
  have hp : n*L+33+8+8*(n*L)≤32*(n+L)*(n+L)+32*(n+L) := by nlinarith
  exact hp.trans_lt h

theorem entry_runs {n L : ℕ} (s : State (width n L)) (r : Input n L)
    (hn : 0<n) (hL : 2≤L)
    (h30 : regVal s 30=n) (h26 : regVal s 26=L)
    (hin : InputRegion s 32 r) :
    let u := resize (splitLen_eq n) (readAt r)
    let d := build (sampleRecords (block1 u) (block2 u) (block3 u))
    ∃ t S alloc k, Runs code s t k ∧ k≤(121*L+97)*n+139 ∧
      CleanRAMDictionaryBlock.Ready t (n*L+33) ((32+n*L)) L 0 alloc d.next .third ∧
      DictAt t (n*L+33) (n*L+33) alloc d S ∧ CountsBound d n ∧
      n*L+33+8≤alloc ∧ alloc≤n*L+33+8+8*(n*L) ∧
      (∀ a : Word (width n L),Outside a (n*L+33) (alloc-(n*L+33)) → t.mem a=s.mem a) ∧
      InputRegion t 32 r ∧ t.bits=s.bits := by
  dsimp only
  have hspace := space_fit n L hL
  have hmul : n*L<2^width n L := by omega
  have hroot : n*L+33<2^width n L := by omega
  have hzero : 0<2^width n L := by omega
  have hone : 1<2^width n L := by omega
  have hw : 4≤2^width n L := by omega
  have hsafe : Safe (width n L) entrySetup (regVal s) := by
    simp [entrySetup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h30,h26,hmul,hroot,show 33<2^width n L by omega,show 32<2^width n L by omega]
  obtain ⟨u,hu,hv,hm,hbits⟩ := block_refines entrySetup s hsafe
  have hstart : Start u (n*L+33) 32 n L := by
    constructor <;> rw [hv] <;>
      simp [entrySetup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h30,h26]
  have hui : InputRegion u 32 r := by
    intro i j
    rw [hm]
    exact hin i j
  obtain ⟨t,S,alloc,k,hk,hkb,ht,hd,hc,ha,ha',hf,hti,htb⟩ :=
    input_build_runs u (n*L+33) 32 r hstart hui hn hw (by omega) (by omega) hspace
  have hrun : Runs code s t (1+9+k) := Runs.seq hu hk
  refine ⟨t,S,alloc,_,hrun,by omega,?_,hd,hc,ha,ha',?_,hti,htb.trans hbits⟩
  · simpa using ht
  · intro a h
    exact (hf a h).trans (congrFun hm a)

#print axioms entry_runs
end AssemblyP1.CleanRAMDictionaryShifted
