import AssemblyP1.CleanRAMGuardedTable
import AssemblyP1.CleanRAMGuardedBestVector

/-! Exact composition of the actual large guard, shared table construction,
and guarded winner selection. The graph and all input reads remain in
place. The shared log table remains available for the near branch even
when there is no large winner. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMPreparedLarge
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMDenseLookup CleanRAMArcLoop CleanObservedGraph CleanGraphPayload
open CleanRAMReachMarks CleanSharedLogScan CleanGuardSuccess CleanCappedScore CleanLinearRuntime
open CleanRAMLargePersistent CleanRAMLargeVectorInit CleanRAMSelection
open CleanLargeCountVector CleanBalanceScanRAM
open CleanRAMCopy (Outside)
variable {L K : ℕ}

def code : Code := .seq CleanRAMGuardedTable.code CleanRAMGuardedBestVector.code

theorem shared_le (n confidence : ℕ) (a : Array (Arc L K))
    (flag : Arc L K → Bool) (accepted : Bool) (hn : L≤n) :
    sharedCap L n confidence (capForLarge n confidence a.toList flag accepted)≤n+L := by
  have hr := nearRmax_le_half L n confidence
  have hc : (capForLarge n confidence a.toList flag accepted).getD 0≤n := by
    cases he : capForLarge n confidence a.toList flag accepted with
    | none => simp
    | some h => simpa using (CleanActualScanBounds.cap_some n confidence a.toList flag accepted h he).1
  unfold sharedCap
  omega

set_option maxHeartbeats 1600000 in
theorem prepared_runs (n confidence : ℕ) (s : State (width n L)) (lo hi d arc p : ℕ)
    (a : Array (Arc L K)) (obs : Arc L K → ℕ) (flag : Arc L K → Bool) (accepted : Bool)
    (h0 : regVal s 0=n) (h1 : regVal s 1=confidence) (h31 : regVal s 31=L)
    (h24 : regVal s 24=d) (h21 : regVal s 21=K)
    (h16 : regVal s 16=arc) (h14 : regVal s 14=p) (h28 : regVal s 28=a.size)
    (h27 : regVal s 27=capacity a) (h29 : regVal s 29=boolWord accepted)
    (hL : 2≤L) (hn : L≤n) (htrain : 0<n/3) (ht : 0<confidence) (htb : confidence≤n+5)
    (ha : ArcListAt s lo hi arc a.toList) (hd : DenseAt s p a obs flag)
    (hb : GraphBounds n a obs) (hK : K≤2*a.size)
    (hl : Layout n L K (sharedCap L n confidence (capForLarge n confidence a.toList flag accepted))
       lo hi d arc p (capacity a) a.size) :
    let large := capForLarge n confidence a.toList flag accepted
    let cap := sharedCap L n confidence large
    ∃ u k,Runs code s u k ∧
      k≤(6*513*(workK+6)+543*(workK+2)+1021)*n*L ∧
      incumbent u=runPrepared L K n a.toList obs flag large (tableLookup n L cap) ∧
      (∀ h z,incumbent u=some (h,z) →
        L≤h ∧ h≤n ∧ validate L h K (vector (n/3) h a.toList obs)=true ∧
        FlatEdges u (edgeBase p (capacity a)) (recordOf (vector (n/3) h a.toList obs)) ∧
        Persistent u cap lo hi d arc p a obs flag) ∧
      regVal u 31=d ∧
      (∀ j ≤ max 2 cap,u.mem (encode _ (d+16+j))=encode _ (tableLookup n L cap j)) ∧
      (∀ x : Word (width n L),Outside x d (16+max 2 cap+1) →
        Scratch x p (capacity a) a.size K → u.mem x=s.mem x) ∧ u.bits=s.bits := by
  dsimp only
  let large := capForLarge n confidence a.toList flag accepted
  let cap := sharedCap L n confidence large
  have hc := shared_le n confidence a flag accepted hn
  obtain ⟨hdesc,harc,hinput,hedge,hKfit,hpfit⟩ := layout_bounds hl
  have hread := hl.readBefore
  have hlog : d+16+max 2 cap+1≤arc := hl.logBefore
  have hA := hl.arcBefore
  have hsize := hb.size
  have hsec : ∀ e∈a.toList,e.entry.second≤n/3 := by
    intro e he
    rw [←CleanRAMLargeMinimum.arc_indices a] at he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact hb.train i
  obtain ⟨v,j,hmax,hv,hj,hopt,hvi,hvl,hvf,hvb⟩ :=
    CleanRAMGuardedTable.prepare_runs n confidence s lo hi d arc p a obs flag accepted
      h0 h1 h31 h24 h21 h16 h14 h28 h27 h29 hL hn ht htb hsize ha hd
      (by omega) (by omega) hsec hb.obs (by change d+16+max 2 cap+1<2^width n L; omega)
  have hmem (i : ℕ) (hi' : i<edge p (capacity a))
      (hsep : i < d ∨ d+16+max 2 cap+1 ≤ i) :
      v.mem (encode _ i)=s.mem (encode _ i) := by
    apply hvf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    change (i < d ∨ d+(16+max 2 cap+1) ≤ i)
    omega
  have hva : ArcListAt v lo hi arc a.toList := by
    apply arcs_frame s v lo hi arc a.toList ha
    · intro i hi' hj'
      simp only [Array.length_toList] at hj'
      exact hmem i (by omega) (Or.inr (by omega))
    · intro i _ hi'
      exact hmem i (by omega) (Or.inl (by omega))
  have hvd : DenseAt v p a obs flag := by
    intro i
    have hi' := id_lt_capacity a i
    refine ⟨?_,?_⟩
    · rw [hmem _ (by omega) (Or.inr (by omega))]; exact (hd i).1
    · rw [hmem _ (by omega) (Or.inr (by omega))]; exact (hd i).2
  have hvinput (h : ℕ) (hh : large=some h) :
      CleanRAMLargeScanInit.Inputs v d n L K arc p (capacity a) a.size h := by
    have he : hmax=h := by
      change (if regVal v 5=0 then none else some (regVal v 4))=large at hopt
      rw [hh] at hopt
      split_ifs at hopt
      exact hvi.capReg.symm.trans (Option.some.inj hopt)
    simpa [he] using hvi
  obtain ⟨u,k,hu,hk,huval,huvec,hu31,huf,hub⟩ :=
    CleanRAMGuardedBestVector.guarded_runs v confidence cap lo hi d arc p a obs flag accepted
      hL hn htrain hc hl hb hK hvi.base hopt rfl hvinput hva hvd hvl
  change ∀ x : Word (width n L),Outside x d (16+max 2 cap+1) → v.mem x=s.mem x at hvf
  have hlogle : Nat.log 2 (n+L+2)≤2*n+2 := by
    have h := Nat.log_le_self 2 (n+L+2)
    omega
  have hnl : n≤n*L := by nlinarith
  have hp : 1≤n*L := by nlinarith
  refine ⟨u,1+j+k,Runs.seq hv hu,?_,huval,huvec,hu31,?_,?_,hub.trans hvb⟩
  · calc
      1+j+k ≤ (6*513*(workK+6))*n*L+(543*(workK+2)+526)*n*L+78*(n*L)+407*(n*L) := by omega
      _ ≤ _ := by ring_nf; omega
  · intro i hi'
    change i ≤ max 2 cap at hi'
    rw [huf _ ?_ ?_]
    · exact hvl i hi'
    · right
      rw [encode_exact _ _ (by omega)]
      omega
    · left
      rw [encode_exact _ _ (by omega)]
      omega
  · intro x hx hy
    rw [huf x (by unfold Outside at *; omega) hy,hvf x hx]

#print axioms prepared_runs
end AssemblyP1.CleanRAMPreparedLarge
