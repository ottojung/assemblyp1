import AssemblyP1.CleanRAMRepScan

/-! Complete junction representative generation from the two exact
class-ID arrays, with scratch initialization, both incidence scans,
and stable compaction. Empty output is handled by a separate fallback. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMJunctionReps
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMJunctionInit CleanRAMJunctionTables CleanRAMRepScan
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open CleanNearIndex ResearchQuestions
variable {w K : ℕ}

def code : Code := .seq CleanRAMJunctionTables.code CleanRAMRepScan.code

theorem tables_preserves (r : Reg) (hr : 24≤r.val) : preserves r CleanRAMJunctionTables.code := by
  have hn (k : Reg) (hk : k.val<24) : r≠k := by intro he; rw [he] at hr; omega
  exact ⟨⟨⟨CleanRAMJunctionInit.setup_preserves r hr,
      CleanSuffixRAMInit.fill_preserves r (hn 1 (by decide)) (hn 2 (by decide)) (hn 3 (by decide)) (hn 4 (by decide))⟩,
      CleanRAMJunctionLoop.preserves_high r hr⟩,
    CleanRAMJunctionScanSetup.shift_preserves r hr,CleanRAMJunctionLoop.preserves_high r hr,
    CleanRAMJunctionScanSetup.wrap_preserves r hr,CleanRAMJunctionLoop.preserves_high r hr⟩

theorem reps_preserves (r : Reg) (hr : 24≤r.val) (h29 : r≠29) : preserves r code :=
  ⟨tables_preserves r hr,scan_preserves r hr h29⟩

theorem junction_runs (s : State w) (np ep base dst : ℕ) (D : DNAGenome)
    (nodes edges : Fin D.len → Fin K) (hr : Input s np ep base K D.len)
    (h30 : regVal s 30=dst) (hw : 4<2^w)
    (hn : np+D.len≤ base) (he : ep+D.len≤ base) (hf : base+4*K≤ dst) (hd : dst+D.len<2^w)
    (hnode : IDsAt s np (List.ofFn fun r=>(nodes r).val))
    (hedge : IDsAt s ep (List.ofFn fun r=>(edges r).val)) :
    let ys := junctionIndices D nodes edges
    ∃ t k,Runs code s t k ∧ k≤32*K+165*D.len+77 ∧
      regVal t 29=dst+ys.length ∧ IDsAt t dst ys ∧
      (∀ x,Outside x base (4*K) → Outside x dst ys.length → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  obtain ⟨u,hu,hur,hum,hum',huf,hub⟩ := tables_runs s np ep base D nodes edges hr hw hn he (by omega) hnode hedge
  have hu30 : regVal u 30=dst :=
    (congrArg Fin.val (run_frame hu (tables_preserves 30 (by decide)))).trans h30
  have hun := CleanRAMJunctionOutgoing.ids_frame s u np _ hnode (fun i hi=>by
    have hi' : i<D.len := by simpa using hi
    apply huf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega)
  have hue := CleanRAMJunctionOutgoing.ids_frame s u ep _ hedge (fun i hi=>by
    have hi' : i<D.len := by simpa using hi
    apply huf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    omega)
  obtain ⟨t,k,ht,hk,ht29,htout,htf,htb⟩ := scan_runs u np ep base dst D nodes edges hur hu30
    (by omega) (by omega) hf hd (by omega) hun hue hum hum'
  exact ⟨t,1+(32*K+116*D.len+57)+k,Runs.seq hu ht,by omega,ht29,htout,
    fun x hx hy=>(htf x hy).trans (huf x hx),htb.trans hub⟩

#print axioms junction_runs
end AssemblyP1.CleanRAMJunctionReps
