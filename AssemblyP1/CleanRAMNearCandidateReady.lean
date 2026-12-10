import AssemblyP1.CleanRAMNearCandidateData

/-! The last constant-size setup before the local-item evaluator.
The return pointer is the only memory modification. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearCandidateReady
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMNearItemSetup CleanRAMNearItemHeader CleanRAMNearPrepareSetup
open CleanRAMNearIndexLayout CleanRAMNearPrepare CleanRAMNearRegion
open CleanRAMNearCandidateInit
open CleanRAMCopy (Outside)
variable {w : ℕ}

def code : Code := .seq (block (arrange.map Arith.instr))
  (.seq CleanRAMNearItemHeader.code CleanRAMNearItemFinish.code)

theorem ready_runs (s original : State w) (base L G ep rp K R term logs aid n : ℕ)
    (hr : CleanRAMNearMatch.Exit s base L G ep rp K R)
    (hm : Header s base term logs aid n original)
    (hb : 32≤base) (hL : 1≤L) (hf : workEnd base L<2^w)
    (ht : term<2^w) (hl : logs<2^w) (ha : aid+1<2^w) (hn : n<2^w) :
    ∃ t,Runs code s t 143 ∧
      ConfigAt t ⟨L,G,itemBase base L,K,R,repIDBase base L,cellBase base L,base,logs,n,spillBase base L⟩ ∧
      CleanRAMLocalItems.Ready t ep (streamBase base L+(L-1)) (itemBase base L) G term aid false ∧
      (∀ r : Reg,r=24 ∨ r=25 ∨ r=26 ∨ r=27 → t.get r=original.get r) ∧
      t.mem (encode w (spillBase base L+9))=encode w (header base) ∧
      (∀ x,x≠encode w (spillBase base L+9) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨hrep,hidx,hstream,hend⟩ := CleanRAMNearCandidateData.range_values base L
  have hsp : endAddr base L<2^w := by unfold endAddr spillBase; omega
  obtain ⟨u,hu,hur,hum,hub⟩ := arrange_runs s base L G ep rp K R hr hL hf
  have hmu : Header u base term logs aid n original := by
    constructor <;> rw [hum]
    exact hm.terminal
    exact hm.logTable
    exact hm.anchor
    exact hm.count
    exact hm.winner24
    exact hm.winner25
    exact hm.winner26
    exact hm.winner27
  obtain ⟨v,hv,hvr,hvm,hvb⟩ := header_runs u base L G ep K R term logs aid n original hur hmu hb
    (by omega) ht hl ha hn
  obtain ⟨t,ht,htcfg,htr,htw,htret,htf,htb⟩ := CleanRAMNearItemFinish.finish_runs v base L G ep K R term logs aid n original hvr hb hsp
  exact ⟨t,Runs.seq hu (Runs.seq hv ht),htcfg,htr,htw,htret,
    fun x hx=>by rw [htf _ hx,hvm,hum],htb.trans (hvb.trans hub)⟩

#print axioms ready_runs
end AssemblyP1.CleanRAMNearCandidateReady
