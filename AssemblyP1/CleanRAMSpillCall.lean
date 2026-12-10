import AssemblyP1.CleanRAMSpill

/-! Compose a fixed callee with a fixed save/restore sequence.
The callee must have a real RAM run and preserve the saved cells and
base register. No runtime function call is treated as one instruction. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMSpillCall
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMSpill

def call (i : ℕ) (rs : List Reg) (body : Code) : Code :=
  .seq (saveCode i rs) (.seq body (restoreCode i rs))

def Saved {w : ℕ} (s t : State w) (base i : ℕ) (rs : List Reg) : Prop :=
  ∀ j : Fin rs.length,t.mem (encode w (base+i+j.val))=s.get (rs.get j)

theorem call_runs {w : ℕ} (s : State w) (base i : ℕ) (rs : List Reg) (body : Code)
    (hb : regVal s 31=base) (hf : base+i+rs.length<2^w)
    (hregs : ∀ r∈rs,r≠30 ∧ r≠31) (hn : rs.Nodup)
    (P : State w → Prop) (budget : ℕ)
    (hbody : ∀ u : State w, Saved s u base i rs →
      (∀ r,r≠30 → u.get r=s.get r) →
      (∀ a : Word w,a.val<base+i ∨ base+i+rs.length≤a.val → u.mem a=s.mem a) →
      u.bits=s.bits →
      ∃ v k,Runs body u v k ∧ k≤budget ∧ Saved s v base i rs ∧
        regVal v 31=base ∧ P v) :
    ∃ t v k,Runs (call i rs body) s t k ∧ P v ∧
      (∀ j : Fin rs.length,t.get (rs.get j)=s.get (rs.get j)) ∧
      t.mem=v.mem ∧ t.bits=v.bits ∧
      (∀ r,r≠30 → r∉rs → t.get r=v.get r) ∧
      regVal t 31=base ∧ k≤16*rs.length+4+budget := by
  obtain ⟨u,hu,hs,hframe,hub,hur⟩ := save_runs s base i rs hb hf (fun r hr=>(hregs r hr).1)
  obtain ⟨v,kv,hv,hkv,hvs,hvb,hP⟩ := hbody u hs hur hframe hub
  obtain ⟨t,ht,hcells,htm,htb,htr⟩ := restore_runs v base i rs hvb hf hregs hn
  have h31 : regVal t 31=base :=
    (congrArg Fin.val (htr 31 (by decide) (fun hm=>(hregs 31 hm).2 rfl))).trans hvb
  refine ⟨t,v,1+(8*rs.length+1)+(1+kv+(8*rs.length+1)),
    Runs.seq hu (Runs.seq hv ht),hP,fun j=>(hcells j).trans (hvs j),htm,htb,htr,h31,by omega⟩

#print axioms call_runs
end AssemblyP1.CleanRAMSpillCall
