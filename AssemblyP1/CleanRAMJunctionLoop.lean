import AssemblyP1.CleanRAMJunctionStep

/-! Linear scan of pairs from two contiguous ID arrays. Processed pairs
appear in reverse order in the summary invariant. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMJunctionLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame CleanRAMNumeric
open CleanRAMJunctionSummary CleanRAMJunctionMem CleanRAMJunctionStep
open CleanRAMCopy (Outside)
variable {w : ℕ}

def code : Code := .loop 23 CleanRAMJunctionStep.body

theorem loop_runs (s : State w) (nodes edges base K : ℕ) (xs done : List Pair)
    (hr : Ready s nodes edges base xs.length) (hm : TableAt s base K done)
    (hx : ∀ p∈xs,p.1<K ∧ p.2<K) (hdone : ∀ p∈done,p.2<K)
    (hn : nodes+xs.length<2^w) (he : edges+xs.length<2^w) (hf : base+2*K<2^w)
    (hns : nodes+xs.length≤ base ∨ base+2*K≤ nodes)
    (hes : edges+xs.length≤ base ∨ base+2*K≤ edges)
    (hi : PairsAt s nodes edges xs) :
    ∃ t,Runs code s t (58*xs.length+1) ∧
      Ready t (nodes+xs.length) (edges+xs.length) base 0 ∧
      TableAt t base K (xs.reverse++done) ∧
      (∀ x,Outside x base (2*K) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  induction xs generalizing s nodes edges done with
  | nil =>
    exact ⟨s,Runs.done hr.count,by simpa using hr,by simpa using hm,fun _ _=>rfl,rfl⟩
  | cons p ps ih =>
    simp only [List.length_cons] at *
    have hp := hx p (by simp)
    obtain ⟨u,hu,hur,hum,huf,hub⟩ :=
      body_runs s nodes edges base K ps.length done p hr (by omega) (by omega) hf hp.1 hp.2
        hdone hm (by simpa using (hi 0 p rfl).1) (by simpa using (hi 0 p rfl).2)
    have hi' : PairsAt u (nodes+1) (edges+1) ps := by
      intro i q hq
      have hil := (List.getElem?_eq_some_iff.mp hq).1
      obtain ⟨hnode,hedge⟩ := hi (i+1) q hq
      constructor
      · rw [huf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hnode
      · rw [huf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hedge
    obtain ⟨t,ht,htr,htm,htf,htb⟩ :=
      ih u (nodes+1) (edges+1) (p::done) hur hum (fun q hq=>hx q (by simp [hq]))
        (fun q hq=>by rcases List.mem_cons.mp hq with rfl|hq; exact hp.2; exact hdone q hq)
        (by omega) (by omega) (by omega) (by omega) hi'
    have hg : (s.get 23).val≠0 := by change regVal s 23≠0; rw [hr.count]; omega
    have hrun : Runs code s t (1+57+(58*ps.length+1)) := Runs.more hg hu ht
    exact ⟨t,by simpa [show ∀ x : ℕ,1+57+(58*x+1)=58*(x+1)+1 by omega] using hrun,
      by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htr,
      by simpa [List.reverse_cons,List.append_assoc] using htm,
      fun x hx=>(htf x hx).trans (huf x hx),htb.trans hub⟩

theorem preserves_high (r : Reg) (hr : 24≤r.val) : preserves r code := by
  have hn (k : Reg) (hk : k.val<24) : r≠k := by
    intro he; rw [he] at hr; omega
  change preserves r CleanRAMJunctionStep.body
  refine ⟨?_,CleanRAMJunctionCell.preserves_control r (by omega),?_⟩
  · simp [reads,block,preserves,preservesInstr,hn 0 (by decide),hn 7 (by decide)]
  · simp [CleanRAMJunctionStep.advance,block,preserves,preservesInstr,Arith.instr,
      hn 6 (by decide),hn 20 (by decide),hn 21 (by decide),hn 23 (by decide)]

#print axioms loop_runs
end AssemblyP1.CleanRAMJunctionLoop
