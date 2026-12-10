import AssemblyP1.CleanRAMLargeScanLoop
import AssemblyP1.CleanRAMLargeScanInit
import AssemblyP1.CleanActualScanBounds

/-! The actual large length selector, from a register-supplied accepted
cap and materialized graph/table to the final winning height and score.
The guard and graph are not recomputed inside the loop. -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AssemblyP1.CleanRAMLargeBest
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMLargeControlMem CleanRAMLargeControl CleanRAMLargePersistent
open CleanRAMLargeScanStep CleanRAMSpill CleanRAMSelection
open CleanRAMArcLoop CleanRAMDenseLookup CleanObservedGraph CleanGraphPayload
open CleanRAMCopy (Outside)
open CleanCappedScore CleanLargeLengthSelection CleanSharedLogScan CleanGuardSuccess
variable {n L K : ℕ}

def readCode : Code := restoreCode 11 incRegs
def code : Code := .seq CleanRAMLargeScanInit.code (.seq CleanRAMLargeScanLoop.code readCode)

theorem read_runs {w : ℕ} (s : State w) (d h left : ℕ) (a : Inc)
    (hd : DynamicAt s d h left a) (hf : d+16<2^w) (ha : a.Fits w) :
    ∃ t,Runs readCode s t 33 ∧ incumbent t=a.value ∧ regVal t 31=d ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨t,ht,htr,htm,htb,htf⟩ := load_runs s d 11 incRegs a.words hd.baseReg
    (by simp [incRegs]; omega) (by decide) (by decide) (by cases a; rfl) ha hd.inc
  change [regVal t 24,regVal t 25,regVal t 26,regVal t 27]=a.words at htr
  simp only [Inc.words,List.cons.injEq,and_true] at htr
  refine ⟨t,ht,?_,(htf 31 (by decide) (by decide)).trans hd.baseReg,htm,htb⟩
  simp [incumbent,candidateAt,signedAt,Inc.value,htr.1,htr.2.1,htr.2.2.1,htr.2.2.2]

theorem initialize_persistent (s t : State (width n L)) (cap lo hi d arc p : ℕ)
    (a : Array (Arc L K)) (obs : Arc L K → ℕ) (flag : Arc L K → Bool)
    (hl : Layout n L K cap lo hi d arc p (capacity a) a.size)
    (hs : StaticAt t d n L K (d+16) arc p (capacity a) a.size)
    (ha : ArcListAt s lo hi arc a.toList) (hm : DenseAt s p a obs flag)
    (hlogs : ∀ j ≤ max 2 cap,s.mem (encode _ (d+16+j))=encode _ (tableLookup n L cap j))
    (hframe : ∀ x : Word (width n L),Outside x d 15 → t.mem x=s.mem x) :
    Persistent t cap lo hi d arc p a obs flag := by
  obtain ⟨hd,harc,hh,hfit,hK,hpfit⟩ := layout_bounds hl
  have hr := hl.readBefore
  have hg := hl.logBefore
  have hp := hl.arcBefore
  have hmem (i : ℕ) (hi' : i < edge p (capacity a)) (hsep : i < d ∨ d+15 ≤ i) :
      t.mem (encode _ i)=s.mem (encode _ i) := by
    apply hframe
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    exact hsep
  refine ⟨hs,?_,?_,?_⟩
  · apply arcs_frame s t lo hi arc a.toList ha
    · intro i hi' hj
      simp only [Array.length_toList] at hj
      exact hmem i (by omega) (Or.inr (by omega))
    · intro i _ hi'
      exact hmem i (by omega) (Or.inl (by omega))
  · intro j
    have hj := id_lt_capacity a j
    refine ⟨?_,?_⟩
    · rw [hmem _ (by omega) (Or.inr (by omega))]
      exact (hm j).1
    · rw [hmem _ (by omega) (Or.inr (by omega))]
      exact (hm j).2
  · intro j hj
    rw [hmem _ (by omega) (Or.inr (by omega))]
    exact hlogs j hj

set_option maxHeartbeats 1600000 in
theorem best_runs (s : State (width n L)) (cap lo hi d arc p hmax : ℕ)
    (a : Array (Arc L K)) (obs : Arc L K → ℕ) (flag : Arc L K → Bool)
    (hL : 2≤L) (hm : 0<n/3) (hc : cap≤n+L)
    (hmaxn : hmax≤n) (hmaxc : hmax≤cap)
    (hl : Layout n L K cap lo hi d arc p (capacity a) a.size)
    (hb : GraphBounds n a obs)
    (hi' : CleanRAMLargeScanInit.Inputs s d n L K arc p (capacity a) a.size hmax)
    (ha : ArcListAt s lo hi arc a.toList) (hdense : DenseAt s p a obs flag)
    (hlogs : ∀ j ≤ max 2 cap,s.mem (encode _ (d+16+j))=encode _ (tableLookup n L cap j)) :
    ∃ t k,Runs code s t k ∧ k≤(20*K+315*a.size+543)*(hmax+1)+179 ∧
      incumbent t=bestLength L K n hmax a.toList obs flag (tableLookup n L cap) ∧
      Persistent t cap lo hi d arc p a obs flag ∧ regVal t 31=d ∧
      (∀ x : Word (width n L),Outside x d 15 → Scratch x p (capacity a) a.size K →
        t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨hd,harc,hinput,hfit,hK,hpfit⟩ := layout_bounds hl
  have hdfit : d+16<2^width n L := by omega
  have hn := nplus_fit n L hL
  obtain ⟨u,hu,hus,hud,hui,huf,hub⟩ :=
    CleanRAMLargeScanInit.initialize_runs s d n L K arc p (capacity a) a.size hmax hi' hdfit (by omega)
  have hup := initialize_persistent s u cap lo hi d arc p a obs flag hl hus ha hdense hlogs huf
  obtain ⟨v,j,new,hv,hj,hvp,hvd,hvi,hval,hvf,hvb⟩ :=
    CleanRAMLargeScanLoop.loop_runs u cap lo hi d arc p 0 (hmax+1) a obs flag Inc.empty
      hL hm hc hl hb hup hud hui (by omega) (by omega)
  obtain ⟨t,ht,htval,ht31,htm,htb⟩ := read_runs v d (0+(hmax+1)) 0 new hvd hdfit hvi
  have hframe (x : Word (width n L)) (hx : Outside x d 15)
      (hy : Scratch x p (capacity a) a.size K) : t.mem x=s.mem x := by
    have hx' : Outside x (d+9) 6 := by unfold Outside at *; omega
    rw [htm,hvf x hx' hy,huf x hx]
  refine ⟨t,1+143+(1+j+33),Runs.seq hu (Runs.seq hv ht),by omega,?_,?_,ht31,hframe,
    htb.trans (hvb.trans hub)⟩
  · rw [htval,hval]
    exact CleanRAMLargeScanLoop.best_fold cap hmax a obs flag
  · exact persistent_frame v t cap lo hi d arc p a obs flag hl hvp (fun x _ _=>congrFun htm x)

theorem guarded_cost (n t hmax : ℕ) (a : Array (Arc L K))
    (flag : Arc L K → Bool) (accepted : Bool)
    (hL : 2≤L) (hn : L≤n) (hE : a.size≤n) (hK : K≤2*a.size)
    (hcap : capForLarge n t a.toList flag accepted=some hmax) :
    (20*K+315*a.size+543)*(hmax+1)+179≤(543*(workK+2)+179)*n*L := by
  have hiter := CleanActualScanBounds.iterations_le n t a.toList flag accepted (by simpa using hE) hL hn
  rw [hcap] at hiter
  simp only [CleanActualScanBounds.iterations,Array.length_toList] at hiter
  have hcoef : 20*K+315*a.size+543≤543*(a.size+1) := by omega
  have hmul := Nat.mul_le_mul_right (hmax+1) hcoef
  have hmul' := Nat.mul_le_mul_left 543 hiter
  calc
    _ ≤ 543*(a.size+1)*(hmax+1)+179 := Nat.add_le_add_right hmul 179
    _ = 543*((hmax+1)*(a.size+1))+179 := by ring
    _ ≤ 543*((workK+2)*n*L)+179 := Nat.add_le_add_right hmul' 179
    _ ≤ _ := by
      have hpos : 1≤n*L := by nlinarith
      have h179 := Nat.mul_le_mul_left 179 hpos
      calc
        _ ≤ 543*((workK+2)*n*L)+179*(n*L) := by omega
        _ = _ := by ring

#print axioms best_runs
#print axioms guarded_cost
end AssemblyP1.CleanRAMLargeBest
