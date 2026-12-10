import AssemblyP1.CleanRAMGraphSupport
import AssemblyP1.CleanVertexIndex

/-! A compact edge's stored pointer+1 gives the suffix address directly,
and subtracting one gives the prefix address. These are actual views
of the original input, rather than newly allocated endpoint words. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMVertexEndpoint
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMGraphCompactEmit CleanRAMGraphCells CleanRAMTrieInsert CleanRAMTrieLookup
open CleanRAMPlacement CleanRAMGraphGatherStep CleanCircularMatcher CleanFixedTrie
open ResearchQuestions OrientedRigidity

variable {w L : ℕ}

def endpoint (suffix : Bool) (u : DNARead L) : DNARead (L-1) :=
  if suffix then winSuffix u else winPrefix u

def setup (suffix : Bool) : List Instr :=
  [.load 1 25,.imm 4 1] ++ (if suffix then [] else [.bin .sub 1 1 4]) ++
    [.mov 0 23,.mov 2 26,.imm 10 0]

theorem view_read (s : State w) (ptr : ℕ) (u : DNARead L)
    (h : ReadAt s ptr u) (suffix : Bool) :
    ReadAt s (ptr+(if suffix then 1 else 0)) (endpoint suffix u) := by
  cases suffix
  · intro i
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero,endpoint,winPrefix]
    exact h ⟨i.val,by have := i.isLt; omega⟩
  · intro i
    simp only [ite_true,endpoint,winSuffix]
    simpa only [Nat.add_assoc,Nat.add_comm 1] using h ⟨i.val+1,by have := i.isLt; omega⟩

theorem setup_runs (s : State w) (row root alloc lo hi : ℕ)
    (p : DNARead L × Entry) (suffix : Bool)
    (hc : EdgeAt s lo hi row p)
    (hr : regVal s 23=root) (hrow : regVal s 25=row)
    (hl : regVal s 26=L-1) (ha : regVal s 16=alloc)
    (hf : hi+1<2^w) (hL : 1≤L) (hw : 4≤2^w) :
    ∃ t ptr k,Runs (block (setup suffix)) s t k ∧ k≤13 ∧
      CleanRAMTrieInsert.Ready t root ptr (L-1) alloc ∧ regVal t 10=0 ∧
      TextAt t.mem ptr (readWord (endpoint suffix p.1)) ∧
      lo≤ ptr ∧ ptr+(L-1)≤ hi ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨a,hlo,hhi,hptr,_,_,_,hread⟩ := hc.1
  let u := (Instr.load 1 25).exec s
  have hu1 : regVal u 1=a+1 := by
    change (s.mem (s.get 25)).val=_
    rw [get_of_regVal s 25 _ hrow (hrow ▸ (s.get 25).isLt),hptr,encode_exact _ _ (by omega)]
  let v := (Instr.imm 4 1).exec u
  have hv1 : regVal v 1=a+1 := hu1
  have hv4 : regVal v 4=1 := encode_exact _ _ (by omega)
  cases suffix
  · let z := (Instr.bin .sub 1 1 4).exec v
    have hz1 : regVal z 1=a := by
      change (CleanRAMArithmetic.sub (v.get 1) (v.get 4)).val=_
      rw [sub_exact]
      change regVal v 1-regVal v 4=_
      rw [hv1,hv4]; omega
    let t := execBlock [.mov 0 23,.mov 2 26,.imm 10 0] z
    have ht : Runs (block (setup false)) s t 13 := block_runs _ _
    refine ⟨t,a,13,ht,by decide,⟨hr,hz1,hl,hv4,ha⟩,encode_exact _ _ (by omega),?_,
      hlo,by omega,rfl,rfl⟩
    change TextAt s.mem a (readWord (endpoint false p.1))
    exact text_of_read s a _ (by simpa using view_read s a p.1 hread false) hw
  · let t := execBlock [.mov 0 23,.mov 2 26,.imm 10 0] v
    have ht : Runs (block (setup true)) s t 11 := block_runs _ _
    refine ⟨t,a+1,11,ht,by decide,⟨hr,hv1,hl,hv4,ha⟩,encode_exact _ _ (by omega),?_,
      by omega,by omega,rfl,rfl⟩
    change TextAt s.mem (a+1) (readWord (endpoint true p.1))
    exact text_of_read s (a+1) _ (view_read s a p.1 hread true) hw

#print axioms setup_runs
end AssemblyP1.CleanRAMVertexEndpoint
