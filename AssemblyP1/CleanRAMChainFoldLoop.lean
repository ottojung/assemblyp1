import AssemblyP1.CleanRAMChainFoldStep

/-! Complete ascending outer fold. The inner chain charge telescopes
against the source write counter, including on nonrealizable graphs. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMChainFoldLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMChainMemory CleanRAMChainSeed CleanRAMChainFoldStep
open CleanRAMAdjacencyLoop (SeqIds)
open CleanObservedGraph
open CleanGraphAssignmentCost (assignStep)
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def code : Code := .loop 27 CleanRAMChainFoldStep.body

set_option maxHeartbeats 1000000 in
theorem fold_runs (s : State w) (base dst i : ℕ) (a : Array (Arc L K))
    (succ : Table a) (seed : Array Bool) (xs : List (Idx a)) (acc : Table a×ℕ)
    (hr : Ready s base dst i xs.length a)
    (hm : RepAt s dst a acc.1) (hs : SuccAt s base a succ) (hb : SeedAt s base a seed)
    (hsize : acc.1.size=a.size) (hseq : SeqIds i xs)
    (hsep : base+2*a.size≤ dst) (hf : dst+a.size+1<2^w) :
    let res := xs.foldl (assignStep a succ seed) acc
    ∃ t k,Runs code s t k ∧ k≤30*(res.2-acc.2)+39*xs.length+1 ∧
      Ready t base dst (i+xs.length) 0 a ∧ RepAt t dst a res.1 ∧
      acc.2≤ res.2 ∧ res.1.size=a.size ∧
      (∀ p,Outside p dst a.size → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  induction xs generalizing s i acc with
  | nil =>
    exact ⟨s,1,Runs.done hr.countReg,by simp,by simpa using hr,hm,le_rfl,hsize,fun _ _=>rfl,rfl⟩
  | cons e xs ih =>
    have he : e.val=i := hseq.1
    have hr' : Ready s base dst e.val (xs.length+1) a := by rw [he]; exact hr
    obtain ⟨u,j,hu,hj,hur,hum,hmono,husize,huf,hub⟩ :=
      body_runs s base dst xs.length a succ acc.1 seed e acc.2 hr' hm hs hb hsize hsep hf
    let nxt := assignStep a succ seed acc e
    have hnxt : assignStep a succ seed (acc.1,acc.2) e=nxt := by cases acc; rfl
    rw [hnxt] at hj hum hmono husize
    have hus := succ_before s u base dst a.size a succ hs hsep (by omega) huf
    have hub' := seed_before s u base dst a.size a seed hb hsep (by omega) huf
    obtain ⟨t,k,ht,hk,htr,htm,htmono,htsize,htf,htb⟩ :=
      ih u (i+1) nxt (by simpa [he] using hur) hum hus hub' husize hseq.2
    have hg : (s.get 27).val≠0 := by change regVal s 27≠0; rw [hr.countReg]; simp
    simp only [List.foldl_cons,List.length_cons]
    change ∃ t k,Runs code s t k ∧
      k≤30*((xs.foldl (assignStep a succ seed) nxt).2-acc.2)+39*(xs.length+1)+1 ∧
      Ready t base dst (i+(xs.length+1)) 0 a ∧ RepAt t dst a (xs.foldl (assignStep a succ seed) nxt).1 ∧
      acc.2≤ (xs.foldl (assignStep a succ seed) nxt).2 ∧ (xs.foldl (assignStep a succ seed) nxt).1.size=a.size ∧
      (∀ p,Outside p dst a.size → t.mem p=s.mem p) ∧ t.bits=s.bits
    exact ⟨t,1+j+k,Runs.more hg hu ht,by omega,
      by rw [show i+(xs.length+1)=i+1+xs.length by omega]; exact htr,
      htm,by omega,htsize,fun p hp=>(htf p hp).trans (huf p hp),htb.trans hub⟩

theorem fold_preserves (r : Reg) (h : r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠8 ∧ r≠13 ∧ r≠14 ∧ r≠22 ∧ r≠23 ∧ r≠25 ∧ r≠26 ∧ r≠27) :
    preserves r code := body_preserves r h

#print axioms fold_runs
end AssemblyP1.CleanRAMChainFoldLoop
