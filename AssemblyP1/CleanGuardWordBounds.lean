import AssemblyP1.CleanActualWordBounds

/-! Guard and balance arithmetic must fit before a candidate or a branch
is accepted. The inequalities below do not assume the successful
statistical event, or even validity of the rounded candidate. -/
set_option autoImplicit false
namespace AssemblyP1.CleanGuardWordBounds
open SourceFaithfulIs ResearchQuestions CleanLinearRuntime CleanGuardSuccess
open CleanScoreWidth CleanCounterWidth CleanActualWordBounds CleanTableCost
open CleanGuardedLengthScan CleanIntegerArithmetic CleanLocalFilter
open CleanLargeScore CleanLargeCountVector CleanObservedGraph CleanVertexIndex
open CleanConcreteComposition CleanRealizableGuard CleanActualScanBounds
open CleanArrayFlow CleanArrayFold CleanArrayBalance

theorem decode_step_bound (n acc : ℕ) (b : Bool) (ha : acc≤n+1) :
    2*acc+(if b then 1 else 0)≤2*n+3 ∧
    min (2*acc+(if b then 1 else 0)) (n+1)≤n+1 := by
  cases b <;> simp <;> omega

theorem decoded_bound (n : ℕ) (bs : List Bool) :
    (decodeCapped n bs).1≤n+1 := by
  rw [decodeCapped_value]
  exact min_le_right _ _

theorem lengthCap_bound (n c : ℕ) : lengthCap (n/3) c≤n := by
  by_cases hc : c=0
  · simp [hc,lengthCap]
  · exact largeHmax_split_le n c (by omega)

theorem repMinimum_bound (L n : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (isRep : Arc L (vertexDictionary (source x y z)).next → Bool) :
    repMinimum (arcList (source x y z)) isRep≤n/3 := by
  unfold repMinimum
  apply minimumPairs_le
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  rw [(entry_counts x y z e (List.mem_filter.mp he).1).1]
  exact multiplicity_le _ _

theorem power_bound (n L : ℕ) (hL : 2≤L) :
    n+L+2<2^W n L ∧ 256≤2^W n L := by
  have h := nL_le_word n L
  have hn : n≤n*L := by nlinarith
  refine ⟨by omega,?_⟩
  change 2^8≤2^W n L
  apply Nat.pow_le_pow_right (by omega)
  unfold W wordBits
  omega

set_option maxHeartbeats 1000000 in
/-- Even if the large statistical/work guard is false, its multiplication
cannot create an oversized intermediate. The precision includes the
fixed numerical constants in the actual guard. -/
theorem guards_fit (n L t h E k : ℕ) (hL : 2≤L)
    (ht : t≤n+5) (hh : h≤n) (hE : E≤n) (hk : k≤n) :
    statK * L^2 * t < 2^(8*W n L) ∧
    h*(E+(Nat.log 2 (n+L+2)+1)) < 2^(8*W n L) ∧
    workK*n*L < 2^(8*W n L) ∧
    L*t < 2^(8*W n L) ∧
    2*nearQ t < 2^(8*W n L) ∧
    64*L < 2^(8*W n L) ∧
    11*(n/3) < 2^(8*W n L) ∧ 10*k < 2^(8*W n L) := by
  let P := 2^W n L
  obtain ⟨hd,hp⟩ := power_bound n L hL
  change n+L+2<P at hd
  change 256≤P at hp
  have hn : n≤P := by omega
  have hl : L≤P := by omega
  have ht' : t≤2*P := by omega
  have hh' : h≤P := by omega
  have he' : E≤P := by omega
  have hk' : k≤P := by omega
  have hlog := Nat.log_le_self 2 (n+L+2)
  have hsum : E+(Nat.log 2 (n+L+2)+1)≤2*P := by omega
  have hs : statK≤P^3 := by
    have h := Nat.pow_le_pow_left hp 3
    unfold statK
    exact (by norm_num : 1000000≤256^3).trans h
  have hl2 := Nat.pow_le_pow_left hl 2
  have hbig := Nat.mul_le_mul (Nat.mul_le_mul hs hl2) ht'
  have hbig' : statK*L^2*t≤2*P^5*P := by nlinarith
  have hstep : 2*P^5*P≤P^7 := by
    have h := Nat.mul_le_mul_right (P^6) (show 2≤P by omega)
    nlinarith
  have hwork := Nat.mul_le_mul hh' hsum
  have hnl := Nat.mul_le_mul hn hl
  have hlt := Nat.mul_le_mul hl ht'
  have hP7 : P^7<2^(8*W n L) := by
    dsimp [P]
    rw [←pow_mul]
    apply Nat.pow_lt_pow_right (by omega)
    have hw : 8≤W n L := by unfold W wordBits; omega
    omega
  have hP3 : P^3≤P^7 := Nat.pow_le_pow_right (by omega) (by omega)
  have hP1 : P≤P^2 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 1≤P) (by omega : 1≤2))
  have hP3' : 256*(P*P)≤P^3 := by
    have h := Nat.mul_le_mul_right (P*P) hp
    nlinarith
  have hP : P≤P*P := by simpa [pow_two] using hP1
  have hsmall : 256*(P*P)≤P^7 := hP3'.trans hP3
  have hN3 : n/3≤P := (Nat.div_le_self _ _).trans hn
  unfold workK nearQ
  refine ⟨(hbig'.trans hstep).trans_lt hP7,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply lt_of_le_of_lt _ (hsmall.trans_lt hP7)
  · exact hwork.trans (by calc
      P*(2*P) = 2*(P*P) := by ring
      _ ≤ 256*(P*P) := Nat.mul_le_mul_right _ (by decide))
  · calc
      16*n*L = 16*(n*L) := by ring
      _ ≤ 16*(P*P) := Nat.mul_le_mul_left _ hnl
      _ ≤ 256*(P*P) := Nat.mul_le_mul_right _ (by decide)
  · exact hlt.trans (by calc
      P*(2*P) = 2*(P*P) := by ring
      _ ≤ 256*(P*P) := Nat.mul_le_mul_right _ (by decide))
  · calc
      2*(32*t) = 64*t := by ring
      _ ≤ 64*(2*P) := Nat.mul_le_mul_left _ ht'
      _ = 128*P := by ring
      _ ≤ 256*P := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 256*(P*P) := Nat.mul_le_mul_left _ hP
  · exact (Nat.mul_le_mul_left 64 hl).trans ((Nat.mul_le_mul_right P (show 64≤256 by decide)).trans (Nat.mul_le_mul_left 256 hP))
  · exact (Nat.mul_le_mul_left 11 hN3).trans ((Nat.mul_le_mul_right P (show 11≤256 by decide)).trans (Nat.mul_le_mul_left 256 hP))
  · exact (Nat.mul_le_mul_left 10 hk').trans ((Nat.mul_le_mul_right P (show 10≤256 by decide)).trans (Nat.mul_le_mul_left 256 hP))

/-- A prefix of the actual balance fold has absolute signed flow at most
the sum of the magnitudes processed so far. -/
theorem flow_bound {K : ℕ} (v : Fin K) (es : List (Fin K × Fin K × ℤ))
    (h : ℕ) (he : ∀ e∈es,|e.2.2|≤(h:ℤ)) :
    |flow v es|≤(es.length*h:ℕ) := by
  induction es with
  | nil => simp [flow]
  | cons e es ih =>
    obtain ⟨i,j,w⟩ := e
    have hw := he (i,j,w) List.mem_cons_self
    have hi := ih (fun e he' => he e (List.mem_cons_of_mem _ he'))
    have hterm : |(if i=v then w else 0)-(if j=v then w else 0)|≤(h:ℤ) := by
      split_ifs <;> simp_all
    simp only [flow,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at *
    exact (abs_add_le _ _).trans (by linarith)

theorem balance_prefix_bound (L n h k : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : 0<n/3)
    (v : Fin (vertexDictionary (source x y z)).next) :
    let es := arcList (source x y z)
    let xs := vector (n/3) h es (guarded graphPrep L _ es).observed
    let ws := (indexedWeights xs).take k
    |(foldUpdates (vertexDictionary (source x y z)).next ws (Array.replicate (vertexDictionary (source x y z)).next 0) (by simp))[v.val]!|≤(n*h:ℕ) := by
  dsimp only
  rw [zero_fold_at]
  apply le_trans (flow_bound _ _ h ?_)
  · have hl : ((indexedWeights (vector (n/3) h (arcList (source x y z))
        (guarded graphPrep L _ (arcList (source x y z))).observed)).take k).length≤n := by
      rw [List.length_take]
      apply (min_le_right _ _).trans
      unfold indexedWeights
      rw [List.length_map,vector_length]
      exact (arc_length_le x y z).trans (by omega)
    exact_mod_cast Nat.mul_le_mul_right h hl
  · intro e he
    have hm := List.mem_of_mem_take he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    have hh := weighted_count_le L n h x y z hL hn p hp
    simp
    exact_mod_cast hh

#print axioms decoded_bound
#print axioms guards_fit
#print axioms repMinimum_bound
#print axioms balance_prefix_bound
end AssemblyP1.CleanGuardWordBounds
