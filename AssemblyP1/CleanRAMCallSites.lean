import AssemblyP1.CleanRAMArithmetic

/-! Instantiate the bounded-word interpretation at the concrete main
branch's calls, including rejected candidates and failed work guards. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMCallSites
open SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open CleanRAMArithmetic CleanActualWordBounds CleanGuardWordBounds
open CleanScoreWidth CleanCounterWidth CleanTableCost
open CleanConcreteComposition CleanGuardSuccess CleanLinearRuntime
open CleanGuardedLengthScan CleanIntegerArithmetic CleanMainComposition
open CleanObservedGraph CleanLargeScore CleanLargeCountVector
open CleanRealizableGuard CleanActualScanBounds CleanSharedLogScan
open CleanNearLengthScan CleanNearIndex CleanFixedTrie CleanReadDictionary
open CleanDictionaryMatcher CleanCandidateLocalScore CleanLocalFilter
open CleanSparseCoverageScore CleanCappedScore CleanFullEstimator
open CleanArrayFlow CleanArrayFold

def RAMScoreFits (n L cap h : ℕ) (xs : List (ℕ × ℕ)) : Prop :=
  ∀ k : ℕ,
    (accumulate (tableLookup n L cap) (xs.take k)).1<2^width n L ∧
    |(accumulate (tableLookup n L cap) (xs.take k)).2|<(2^width n L:ℕ) ∧
    |(accumulate (tableLookup n L cap) xs).2 -
      (n-2*(n/3):ℕ)*(tableLookup n L cap h:ℤ)|<(2^width n L:ℕ) ∧
    |(accumulate (tableLookup n L cap) xs).2 -
      (n-2*(n/3):ℕ)*(tableLookup n L cap h:ℤ) -
      6*h*(tableLookup n L cap 2:ℤ)|<(2^width n L:ℕ)

theorem score_widen {n L cap h : ℕ} {xs : List (ℕ × ℕ)}
    (hf : ScoreFits n L cap h xs) : RAMScoreFits n L cap h xs := by
  intro k
  obtain ⟨a,b,c,d⟩ := hf k
  exact ⟨widen (by decide : 11≤16) a,
    widenSigned (by decide : 11≤16) b,
    widenSigned (by decide : 11≤16) c,
    widenSigned (by decide : 11≤16) d⟩

theorem actual_guard_fit (L n : ℕ) (bs : List Bool)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) :
    let es := arcList (source x y z)
    let info := guarded graphPrep L _ es
    let k := repMinimum es info.isRep
    let h := lengthCap (n/3) k
    let t := (decodeCapped n bs).1+4
    statK*L^2*t<2^width n L ∧
    h*(es.length+(Nat.log 2 (n+L+2)+1))<2^width n L ∧
    workK*n*L<2^width n L ∧
    L*t<2^width n L ∧ 2*nearQ t<2^width n L ∧
    64*L<2^width n L ∧ 11*(n/3)<2^width n L ∧ 10*k<2^width n L := by
  dsimp only
  let es := arcList (source x y z)
  let info := guarded graphPrep L _ es
  let k := repMinimum es info.isRep
  let t := (decodeCapped n bs).1+4
  have ht : t≤n+5 := by have := decoded_bound n bs; dsimp [t]; omega
  have hE : es.length≤n := (arc_length_le x y z).trans (by omega)
  have hk : k≤n := (repMinimum_bound L n x y z info.isRep).trans (by omega)
  obtain ⟨a,b,c,d,e,f,g,j⟩ := guards_fit n L t (lengthCap (n/3) k) es.length k hL
    ht (lengthCap_bound n k) hE hk
  exact ⟨widen (by decide : 8≤16) a,widen (by decide : 8≤16) b,
    widen (by decide : 8≤16) c,widen (by decide : 8≤16) d,
    widen (by decide : 8≤16) e,widen (by decide : 8≤16) f,
    widen (by decide : 8≤16) g,widen (by decide : 8≤16) j⟩

def FilterFits (n L h : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  let m := n/3
  let k := minimumPairs ps
  9*m<2^width n L ∧ 11*m<2^width n L ∧ 10*h*k<2^width n L ∧
  ∀ p∈ps,20*p.1*m+h*k<2^width n L ∧
    20*h*p.2+h*k<2^width n L ∧ 2*h*p.2+m<2^width n L ∧ 2*m<2^width n L

theorem filter_fit (n L h : ℕ) (ps : List (ℕ × ℕ))
    (hL : 2≤L) (hh : h≤n+L) (hp : ∀ p∈ps,p.1≤h ∧ p.2≤n/3) :
    FilterFits n L h ps := by
  let k := minimumPairs ps
  have hk : k≤n/3 := minimumPairs_le ps _ (fun p h => (hp p h).2)
  have hb := filter_bound_fit n L hL
  have ⟨a,b,c,_,_,_,_⟩ := filterArithmetic_le (n/3) h 0 0 k (n+L)
    (by omega) hh (by omega) (by omega) (by omega)
  refine ⟨a.trans_lt hb,b.trans_lt hb,c.trans_lt hb,?_⟩
  intro p he
  have hphe := hp p he
  obtain ⟨_,_,_,d,e,f,g⟩ := filterArithmetic_le (n/3) h p.1 p.2 k (n+L)
    (by omega) hh (hphe.1.trans hh) (by omega) (by omega)
  exact ⟨d.trans_lt hb,e.trans_lt hb,f.trans_lt hb,g.trans_lt hb⟩

theorem near_call_fits (L n t : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (D : DNAGenome) (hL : 2≤L) (hn : L≤n) (hD : D∈nearList L n t x) :
    let es := arcList (source x y z)
    let info := guarded graphPrep L _ es
    let cap := sharedCap L n t (capForLarge n t es info.isRep info.accepted)
    let I := indexer minStart L D
    let cells := localCells D L I.capacity I.ids
        (fromDictionary (build (sampleRecords x y z)))
    RAMScoreFits n L cap D.len (pairs I.capacity cells) ∧
      FilterFits n L D.len (representativePairs cells I.representatives) := by
  dsimp only
  have hc := sharedCap_le L n t (arcList (source x y z))
    (guarded graphPrep L _ (arcList (source x y z))) hn
  refine ⟨score_widen (near_score_fits L n t _ x y z D hL hn hc hD),?_⟩
  have hh := nearList_cap L n t x D hD
  have hr := nearRmax_le_half L n t
  exact filter_fit n L D.len _ hL (by omega) (near_training_bounds L n t x y z D hL hD)

theorem large_call_fits (L n t h cap : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : L≤n) (hm : 0<n/3)
    (hcap : capForLarge n t (arcList (source x y z))
      (guarded graphPrep L _ (arcList (source x y z))).isRep
      (guarded graphPrep L _ (arcList (source x y z))).accepted=some cap)
    (hh : h≤cap) :
    let es := arcList (source x y z)
    let info := guarded graphPrep L _ es
    let xs := vector (n/3) h es info.observed
    RAMScoreFits n L (sharedCap L n t (some cap)) h (holdoutPairs xs) ∧
      FilterFits n L h (repPairs info.isRep xs) := by
  dsimp only
  have hmax := (cap_some _ _ _ _ _ _ hcap).1
  have hc := sharedCap_le L n t (arcList (source x y z))
    (guarded graphPrep L _ (arcList (source x y z))) hn
  rw [hcap] at hc
  exact ⟨score_widen (large_score_fits L n h _ x y z hL hm (hh.trans hmax) hc),
    filter_fit n L h _ hL (by omega) (large_training_bounds L n h x y z hL hm)⟩

/-- Even the intermediate update inside the two-endpoint balance update
fits, before the opposite signed update is applied. -/
theorem balance_step_fits (n L h : ℕ) (a b : ℤ)
    (hL : 2≤L) (hh : h≤n) (ha : |a|≤(n*h:ℕ)) (hb : |b|≤(h:ℕ)) :
    |a+b|<(2^width n L:ℕ) ∧ |a-b|<(2^width n L:ℕ) := by
  have hpoly : n*h+h≤32*(n+L)*(n+L)+32*(n+L) := by
    have := Nat.mul_le_mul_left n hh
    nlinarith
  have hbound : ((n*h+h:ℕ):ℤ)<(2^width n L:ℕ) := by
    exact_mod_cast hpoly.trans_lt (filter_bound_fit n L hL)
  have hsum : |a|+|b|<(2^width n L:ℕ) := by
    calc |a|+|b| ≤ (n*h:ℕ)+(h:ℕ) := add_le_add ha hb
      _ = ((n*h+h:ℕ):ℤ) := by push_cast; rfl
      _ < (2^width n L:ℕ) := hbound
  exact ⟨(abs_add_le a b).trans_lt hsum,(abs_sub a b).trans_lt hsum⟩

/-- Address width for a bounded-record schedule using up to 64 allocated
words per charged visit, plus the null address. This bounds address
arithmetic; it is not a theorem about the native Lean allocator. -/
theorem addresses_fit (n L charge : ℕ) (hL : 2≤L)
    (hc : charge≤61488*(n*L+L)) :
    64*charge+1<2^width n L := by
  let P := 2^W n L
  have hdim : n*L+L+2<P := nL_le_word n L
  have hP : 256≤P := (power_bound n L hL).2
  have hc' : 64*61488+1≤P^3 :=
    (by norm_num : 64*61488+1≤(256:ℕ)^3).trans (Nat.pow_le_pow_left hP 3)
  have hm := Nat.mul_le_mul hc' (show n*L+L+1≤P by omega)
  have hbudget : 64*charge+1≤P^4 := by
    calc 64*charge+1 ≤ (64*61488+1)*(n*L+L+1) := by nlinarith
      _ ≤ P^3*P := hm
      _ = P^4 := by ring
  apply hbudget.trans_lt
  dsimp [P,width]
  rw [←pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have hw : 1≤W n L := by unfold W wordBits; omega
  omega

#print axioms actual_guard_fit
#print axioms near_call_fits
#print axioms large_call_fits
#print axioms balance_step_fits
#print axioms addresses_fit
end AssemblyP1.CleanRAMCallSites
