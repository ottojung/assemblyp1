import AssemblyP1.CleanRAMWinnerCopy

/-! Score-selection refinement with the actual replacement flag, so a
near winner can be persisted without comparing scores a second time. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMScoreFlag
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMSelection CleanRAMScoreSelection
open CleanSparseCoverageScore CleanCappedScore CleanRAMCallSites
open CleanRAMSparseAccum (FlatMem LogMem)
open CleanRAMSparseLoop (Ready)

def better (old new : Option (ℕ × ℤ)) : Bool :=
  match new,old with
  | none,_ => false
  | some _,none => true
  | some b,some a => decide (a.2<b.2)

theorem wants_iff {w : ℕ} (s : State w) :
    wants s ↔ better (incumbent s) (incoming s)=true := by
  by_cases hi : regVal s 22=0
  · simp [wants,incumbent,incoming,candidateAt,better,hi]
  · by_cases ho : regVal s 26=0
    · simp [wants,incumbent,incoming,candidateAt,better,hi,ho]
    · simp [wants,incumbent,incoming,candidateAt,better,hi,ho]

theorem pick_eq (old new : Option (ℕ × ℤ)) :
    (match new with
      | none => old
      | some b => CleanStreamSelection.pick old b) =
    if better old new then new else old := by
  cases new with
  | none => rfl
  | some b =>
    cases old with
    | none => rfl
    | some a => simp [better,CleanStreamSelection.pick]

theorem selection_frame (r : Reg) (h24 : r≠24) (h25 : r≠25)
    (h26 : r≠26) (h27 : r≠27) (h29 : r≠29) (h30 : r≠30) :
    preserves r CleanRAMSelection.code := by
  simp [CleanRAMSelection.code,replaceInstrs,preserves,preservesInstr,block,
    choose_preserves r h29 h30,h24,h25,h26,h27]

theorem score_select_flag {n L cap h m : ℕ}
    (s : State (width n L)) (cur logBase : ℕ)
    (xs : List (ℕ × ℕ)) (hn : 1≤n) (hL : 2≤L) (hc : cap≤n+L)
    (hm : m≤n) (hh : h≤n+L)
    (hr : Ready cur logBase 0 0 xs s)
    (hf : FlatMem s cur xs)
    (hl : LogMem (n:=n) (L:=L) (cap:=cap) s logBase (h::2::xs.map Prod.snd))
    (hcur : cur+2*xs.length<2^width n L)
    (haddr : ∀ j∈h::2::xs.map Prod.snd,logBase+j<2^width n L)
    (hfit : RAMScoreFits n L cap h xs)
    (h11 : regVal s 11=m) (h12 : regVal s 12=h) :
    let new := (sparseScore (tableLookup n L cap) m h xs).map
      (fun z=>(regVal s 28,z))
    ∃ t k,Runs CleanRAMScoreSelection.code s t k ∧
      incumbent t=(if better (incumbent s) new then new else incumbent s) ∧
      regVal t 29=(if better (incumbent s) new then 1 else 0) ∧
      regVal t 28=regVal s 28 ∧ regVal t 31=regVal s 31 ∧
      t.mem=s.mem ∧ t.bits=s.bits ∧ k≤24*xs.length+61 := by
  have hw := (CleanRAMScoreReady.penalty_fits n L cap m h hn hL hc hm hh).2.1
  obtain ⟨u,ku,hu,hscore,hum,hub,hku⟩ :=
    CleanRAMScoreReady.score_from_table s cur logBase xs hn hL hc hm hh hr hf hl hcur haddr hfit h11 h12
  have hframe (r : Reg) (hr : 24≤r.val) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (score_frame r hr))
  have hinc : incumbent u=incumbent s :=
    candidate_frame s u 26 25 24 27 (hframe 26 (by decide)) (hframe 25 (by decide))
      (hframe 24 (by decide)) (hframe 27 (by decide))
  have hnew := incoming_eq u (score_flags (by omega) hu)
  rw [hscore,hframe 28 (by decide)] at hnew
  obtain ⟨t,kt,ht,hout,htm,htb,hkt⟩ := selection_runs u (by omega)
  have hflag := CleanRAMWinnerCopy.selection_flag (by omega) ht
  have hf28 : regVal t 28=regVal s 28 :=
    (congrArg Fin.val (run_frame ht (selection_frame 28 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)))).trans (hframe 28 (by decide))
  have hf31 : regVal t 31=regVal s 31 :=
    (congrArg Fin.val (run_frame ht (selection_frame 31 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)))).trans (hframe 31 (by decide))
  refine ⟨t,1+ku+kt,Runs.seq hu ht,?_,?_,hf28,hf31,htm.trans hum,htb.trans hub,by omega⟩
  · rw [hout]
    calc _ = (if better (incumbent u) (incoming u) then incoming u else incumbent u) := pick_eq _ _
         _ = _ := by rw [hinc,hnew]
  · rw [hflag]
    have he := wants_iff u
    rw [hinc,hnew] at he
    by_cases h : wants u
    · rw [ite_eq_left h,ite_eq_left (he.mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun e=>h (he.mpr e))]

#print axioms score_select_flag
end AssemblyP1.CleanRAMScoreFlag
