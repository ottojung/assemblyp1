import AssemblyP1.CleanConcreteComposition

/-! Explicit indexed input and explicit materialized output for the
clean estimator. The theorem applies to every input, not just those
on which the statistical correctness event holds. -/
set_option autoImplicit false
namespace AssemblyP1.CleanExplicitOutput
open SourceFaithfulIs ResearchQuestions CleanConcreteComposition
open CleanMainComposition CleanNearLengthScan CleanNearIndex
open CleanObservedGraph CleanVertexIndex CleanLargeLengthSelection
open CleanSharedLogScan CleanLargeEvaluation CleanLargeCountVector
open CleanWeightedRealizer CleanDenseSpelling CleanStackSpelling
open CleanStreamSelection CleanFixedTrie CleanReadDictionary CleanDictionaryMatcher
open CleanActualScanBounds CleanLinearRuntime CleanExecutableShortcut
open CleanExecutableContract CleanBinaryInput CleanTripleSplit CleanFullEstimator
open CleanRealizableGuard CleanMinimaxDefinition CleanBoundaryL
open FiniteReadRecovery FiniteReadRecoveryGenome
variable {L K : ℕ}

theorem fallback_len (L : ℕ) (hL : 1≤L) :
    (CleanStatisticalTheorem.fallback L).len=L := by
  simp [CleanStatisticalTheorem.fallback,hL]

theorem realize_len_le (L K h : ℕ) (xs : Weighted L K)
    (hL : 1≤L) (ht : total xs=h) :
    (realize L K h xs).len ≤ max L h := by
  unfold realize realizeDense
  split_ifs with he
  · dsimp only
    split_ifs with hc
    · have hs := checkTour_length (graph xs) _ _ hc
      rw [graph_total,ht] at hs
      unfold spell
      split_ifs <;> simp_all [spellNonempty,fallback_len]
    · rw [fallback_len L hL]; exact le_max_left _ _
  · rw [fallback_len L hL]; exact le_max_left _ _

theorem near_winner_len (index : Indexer) (L n t : ℕ)
    (x : Fin (n/3) → DNARead L) (m : Matcher) (aid : ℕ)
    (logs : ℕ → ℕ) (D : DNAGenome) (s : ℤ)
    (hh : CleanNearLengthScan.run index L n t x m aid logs=some (D,s)) :
    D.len≤L+nearRmax L n t := by
  have hv := scan_valid (candidateScore index m aid n L logs) (nearList L n t x)
  change Valid _ _ (CleanNearLengthScan.run index L n t x m aid logs) at hv
  rw [hh] at hv
  exact nearList_cap L n t x D hv.1

theorem large_winner_len_total (L K n t : ℕ)
    (es : List (Arc L K)) (info : LargeInfo L K) (logs : ℕ → ℕ)
    (h : ℕ) (s : ℤ)
    (hh : runPrepared L K n es info.observed info.isRep
        (capForLarge n t es info.isRep info.accepted) logs=some (h,s)) :
    h≤n ∧ total (vector (n/3) h es info.observed)=h := by
  cases hc : capForLarge n t es info.isRep info.accepted with
  | none => simp [hc,runPrepared] at hh
  | some cap =>
    simp only [hc,runPrepared] at hh
    have hv := bestLength_valid L K n cap es info.observed info.isRep logs
    rw [hh] at hv
    have hlen := List.mem_range.mp hv.1
    have hscore := hv.2.1
    have hcap := (cap_some n t es info.isRep info.accepted cap hc).1
    unfold lengthScore at hscore
    cases he : evaluateLength L K n h es info.observed info.isRep logs with
    | none => simp [he] at hscore
    | some p =>
      obtain ⟨xs,k⟩ := p
      obtain ⟨rfl,hv,_,_,_⟩ := eval_valid es info.observed info.isRep logs xs k he
      unfold validate at hv
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
      exact ⟨by omega,hv.1.2⟩

theorem prepared_len (L n t : ℕ) (x : Fin (n/3) → DNARead L)
    (d : Dictionary) (es : List (DNARead L × Entry))
    (info : LargeInfo L (vertexDictionary es).next) (anchor : Entry)
    (hL : 1≤L) :
    (prepared (indexer minStart) realize L n t x d es info anchor).len≤n+L := by
  unfold prepared
  dsimp only
  let arcs := arcList es
  let cap := capForLarge n t arcs info.isRep info.accepted
  let logs := CleanCappedScore.tableLookup n L (sharedCap L n t cap)
  let near := CleanNearLengthScan.run (indexer minStart) L n t x (fromDictionary d) anchor.id logs
  let large := runPrepared L _ n arcs info.observed info.isRep cap logs
  change (CleanDeferredWinner.choose _ _ near large).len≤_
  have hn : ∀ D s,near=some (D,s) → D.len≤n+L := by
    intro D s h
    have hh := near_winner_len _ _ _ _ _ _ _ _ D s h
    have hr := nearRmax_mul_le L n t
    -- A nonempty near list implies its positive pair budget.
    have hv := scan_valid (candidateScore (indexer minStart) (fromDictionary d) anchor.id n L logs)
      (nearList L n t x)
    change Valid _ _ near at hv
    rw [h] at hv
    have hmem := hv.1
    have hq : 0<t := by
      by_contra hz
      have ht : t=0 := by omega
      subst t
      simp [nearList,nearQ] at hmem
    have hp : 1≤ L*t := Nat.mul_pos (by omega) hq
    have hrr := Nat.mul_le_mul_left (nearRmax L n t) hp
    omega
  have hl : ∀ h s,large=some (h,s) →
      (realize L _ h (vector (n/3) h arcs info.observed)).len≤n+L := by
    intro h s hh
    obtain ⟨hh,ht⟩ := large_winner_len_total _ _ n t arcs info logs h s hh
    exact (realize_len_le L _ h _ hL ht).trans (by omega)
  cases hnear : near with
  | none =>
    cases hlarge : large with
    | none => simp [CleanDeferredWinner.choose,fallback_len L hL]
    | some p =>
      obtain ⟨h,s⟩ := p
      exact hl h s hlarge
  | some p =>
    obtain ⟨D,s⟩ := p
    cases hlarge : large with
    | none => exact hn D s hnear
    | some p =>
      obtain ⟨h,v⟩ := p
      simp only [CleanDeferredWinner.choose]
      split_ifs
      · exact hn D s hnear
      · exact hl h v hlarge

theorem main_len (L n t : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 1≤L) :
    (main (indexer minStart) (guarded graphPrep) realize L n t x y z).len≤n+L := by
  unfold main
  split_ifs
  · dsimp only
    split
    · simp [fallback_len L hL]
    · exact prepared_len _ _ _ _ _ _ _ _ hL
  · simp [fallback_len L hL]

theorem base_len (L n : ℕ) (bs : List Bool) (r : Fin n → DNARead L)
    (hL : 1≤L) :
    (baseBits (main (indexer minStart) (guarded graphPrep) realize) L n bs r).len≤n+L := by
  unfold baseBits baseRuleExec
  split_ifs
  · unfold runMain
    exact main_len _ _ _ _ _ _ hL
  · simp [fallback_len L hL]

theorem concrete_len (L n : ℕ) (bs : List Bool) (r : Fin n → DNARead L)
    (hL : 1≤L) : (concreteClean L n bs r).len≤n+L := by
  unfold concreteClean concreteIndexed concrete completeBits
  rw [dite_eq_left (by omega : 0<L)]
  split_ifs with hn
  · unfold CleanACRotation.compose
    dsimp only
    split_ifs
    · simp [CleanFullLength.readGenome]
    · exact (base_len _ _ _ _ hL).trans (by omega)
  · simp [fallback_len L hL]

/-- Explicit rectangular input; each row is a vector of L DNA symbols
backed by an array. The API has no genome-length or ceiling argument. -/
abbrev Input (n L : ℕ) := Vector (Vector DNA L) n

def readAt {n L : ℕ} (r : Input n L) : Fin n → DNARead L :=
  fun i j => (r.get i).get j

def materialize {n L : ℕ} (r : Fin n → DNARead L) : Input n L :=
  Vector.ofFn (fun i => Vector.ofFn (r i))

theorem readAt_materialize {n L : ℕ} (r : Fin n → DNARead L) :
    readAt (materialize r)=r := by
  funext i j
  simp [materialize,readAt,Vector.get]
  congr 1

/-- The estimator returns a flat explicit array, including shortcut
and near winners that internally retain read-indexing closures. -/
def output {n L : ℕ} (bs : List Bool) (r : Input n L) : Array DNA :=
  let D := concreteClean L n bs (readAt r)
  Array.ofFn D.sym

theorem output_size {n L : ℕ} (bs : List Bool) (r : Input n L)
    (hL : 1≤L) : (output bs r).size≤n+L := by
  simp only [output,Array.size_ofFn]
  exact concrete_len _ _ _ _ hL

def explicitGenome (D : DNAGenome) : DNAGenome :=
  let a := Array.ofFn D.sym
  ⟨D.len,D.len_pos,fun i=>a[i.val]'(by simpa [a] using i.isLt)⟩

theorem explicitGenome_eq (D : DNAGenome) : explicitGenome D=D := by
  cases D
  simp [explicitGenome,Array.getElem_ofFn]

def outputGenome {n L : ℕ} (bs : List Bool) (r : Input n L) : DNAGenome :=
  explicitGenome (concreteClean L n bs (readAt r))

theorem outputGenome_eq {n L : ℕ} (bs : List Bool) (r : Input n L) :
    outputGenome bs r=concreteClean L n bs (readAt r) :=
  explicitGenome_eq _

open scoped Classical in
theorem competitiveOutput (B L m n : ℕ) (δ : ℝ) (bs : List Bool)
    (hbits : bitsVal bs=exponent δ) (hL : 2≤L) (hLB : L≤B)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (hm : Feasible B L m δ)
    (hn : 10000000000*m≤n) :
    ∀ S,InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (outputGenome bs (materialize r)) S)≤δ := by
  intro S hS
  simpa only [outputGenome_eq,readAt_materialize] using
    competitiveClean B L m n δ bs hbits hL hLB hδ0 hδ hm hn S hS

#print axioms concrete_len
#print axioms output_size
#print axioms competitiveOutput
end AssemblyP1.CleanExplicitOutput
