import AssemblyP1.CleanRAMPreparedEval
import AssemblyP1.CleanRAMNearRegion

/-! The prepared near evaluator's candidate, persistent winner, two
pair arrays and spill cells occupy a single fixed-size region. Its
layout is independent of which candidate is accepted. Shared tables
precede this region; the actual candidate preparation and whole-program
allocation are still separate obligations. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearLayout
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMCopy
open CleanRAMPlacement CleanRAMNearWinner CleanRAMNearScoreSetup
open CleanRAMPreparedEval CleanRAMCallSites
open CleanRAMSparseAccum (FlatMem LogMem)
open CleanCappedScore CleanNearLengthScan CleanNearIndex CleanLinearRuntime
open CleanCandidateLocalScore CleanLocalFilter CleanNearRuntime
open CleanConcreteComposition CleanReadDictionary CleanFixedTrie
open CleanDictionaryMatcher CleanActualWordBounds CleanScoreWidth
open ResearchQuestions

open CleanRAMNearRegion

/-- Candidate-local bounds use the actual source index and arrays.
No successful-sample or candidate acceptance hypothesis is needed. -/
theorem source_bounds (L n t : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (D : DNAGenome) (hL : 2≤L) (hD : D∈nearList L n t x) :
    let I := indexer minStart L D
    let cs := localCells D L I.capacity I.ids (fromDictionary (build (sampleRecords x y z)))
    let ps := representativePairs cs I.representatives
    let xs := pairs I.capacity cs
    D.len≤2*L ∧ ps.length≤2*L ∧ xs.length≤5*L ∧
      (∀ p∈ps,p.1≤D.len ∧ p.2≤n/3) ∧
      (∀ p∈xs,p.2≤D.len) := by
  let I := indexer minStart L D
  let cs := localCells D L I.capacity I.ids (fromDictionary (build (sampleRecords x y z)))
  let ps := representativePairs cs I.representatives
  let xs := pairs I.capacity cs
  have hlen := nearList_cap L n t x D hD
  have hhalf := nearRmax_le_half L n t
  have hh : 2*D.len≤3*L := by omega
  have hp := indexer_rep_length minStart L D
  have hc := indexer_cap minStart L D
  change I.representatives.length≤D.len at hp
  change I.capacity≤2*(D.len+L-1)+1 at hc
  have hps : ps.length=I.representatives.length := reps_length _ _
  have hxs : xs.length=I.capacity := pairs_length _ _
  have hLG := nearList_length_gt L n t x D hD
  have hi : IndexValid L D I := indexer_valid minStart minStart_valid
    CleanSuffixRedirectMembership.suffixValid L D hL hLG.le
  change D.len≤2*L ∧ ps.length≤2*L ∧ xs.length≤5*L ∧
      (∀ p∈ps,p.1≤D.len ∧ p.2≤n/3) ∧ (∀ p∈xs,p.2≤D.len)
  refine ⟨by omega,by omega,by omega,near_training_bounds L n t x y z D hL hD,?_⟩
  intro p hp'
  exact (localPair_bounds D L I.capacity (by omega) I.ids hi.1 x y z p hp').2

/-- The prepared evaluator's address and descriptor fit hypotheses follow
from this region layout. The only remaining supplied data are the actual
representations to be constructed by the preceding preparation stage. -/
theorem layout_runs {n L cap m : ℕ} (s : State (width n L))
    (base logBase : ℕ) (D : DNAGenome) (a : Option (DNAGenome × ℤ))
    (anchor : Bool) (ps xs : List (ℕ×ℕ))
    (hL : 2≤L) (hn : L≤n) (hc : cap≤n+L) (hm : m≤n)
    (hh : D.len≤cap) (hDcap : D.len≤2*L)
    (hpsLen : ps.length≤2*L) (hxsLen : xs.length≤5*L)
    (hp : ∀ p∈ps,p.1≤D.len ∧ p.2≤n/3) (hx : ∀ p∈xs,p.2≤D.len)
    (hfit : RAMScoreFits n L cap D.len xs)
    (hbase : endAddr base L<2^width n L)
    (hlogs : logBase+max 2 cap+1≤base)
    (haC : ∀ E z,a=some (E,z) → E.len≤2*L)
    (hD : ReadAt s base D.sym) (ha : WinnerAt s (winnerBase base L) a)
    (hi : CleanRAMPassesPairs.Inputs s (repsBase base L) ps.length (n/3) D.len)
    (hps : FlatMem s (repsBase base L) ps) (hf : FlatMem s (pairsBase base L) xs)
    (hl : LogMem (n:=n) (L:=L) (cap:=cap) s logBase (D.len::2::xs.map Prod.snd))
    (h23 : regVal s 23=(if anchor then 1 else 0)) (h28 : regVal s 28=D.len)
    (h31 : regVal s 31=spillBase base L)
    (hcfg : ConfigMem s (spillBase base L) xs.length (pairsBase base L)
      logBase m D.len base (winnerBase base L)) :
    ∃ u k, Runs CleanRAMPreparedEval.code s u k ∧
      WinnerAt u (winnerBase base L)
        (select a D (preparedScore anchor n D.len m (tableLookup n L cap) ps xs)) ∧
      (∀ b : Word (width n L),Outside b (spillBase base L) 2 →
        Outside b (winnerBase base L) (2*L) → u.mem b=s.mem b) ∧
      u.bits=s.bits ∧ k≤400*L := by
  have hb : base+20*L+64<2^width n L := hbase
  have hj (j : ℕ) (hjmem : j∈D.len::2::xs.map Prod.snd) : j ≤ max 2 cap := by
    simp only [List.mem_cons,List.mem_map] at hjmem
    rcases hjmem with he|he|⟨p,hp',he⟩
    · subst j; omega
    · subst j; omega
    · subst j; have := hx p hp'; omega
  have hnfit : n+L+2<2^width n L :=
    widen (n:=n) (L:=L) (k:=1) (by decide)
      (by simpa using (CleanGuardWordBounds.power_bound n L hL).1)
  have hcfgFit : ∀ i : Fin 7,
      (values xs.length (pairsBase base L) logBase m D.len base (winnerBase base L))[i.val]!<
        2^width n L := by
    intro i
    fin_cases i <;> simp [values,pairsBase,winnerBase] <;> omega
  obtain ⟨u,k,hu,hua,hum,hub,hk⟩ :=
    prepared_runs s (repsBase base L) (pairsBase base L) logBase base
      (winnerBase base L) (spillBase base L) (2*L) D a anchor ps xs
      (by omega) hL hc hm (by omega) hDcap haC hD ha hp hi
      (by unfold repsBase; omega) hps hf hl (by unfold pairsBase; omega)
      (fun j hj' => by have := hj j hj'; omega) hfit h23 h28 h31
      (by unfold spillBase; omega) hcfg hcfgFit
      (by omega) (by unfold winnerBase; omega)
      (Or.inl (by unfold winnerBase; omega))
      (Or.inl (by unfold pairsBase spillBase; omega))
      (fun j hj' => Or.inl (by have := hj j hj'; unfold spillBase; omega))
      (Or.inl (by unfold spillBase; omega))
      (Or.inl (by unfold winnerBase spillBase; omega))
  exact ⟨u,k,hu,hua,hum,hub,prepared_cost L D.len ps.length xs.length k hL hDcap hpsLen hxsLen hk⟩


/-- Invoke the prepared evaluator with the actual near source data.
This discharges all local length, numeric and address conditions from
the concrete estimator and the workspace. It does not yet construct
the arrays or initialize their registers. -/
theorem actual_layout_runs {n L t cap : ℕ} (s : State (width n L))
    (base logBase aid : ℕ) (D : DNAGenome) (a : Option (DNAGenome × ℤ))
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : L≤n) (hc : cap≤n+L) (hh : D.len≤cap)
    (hnear : D∈nearList L n t x)
    (hbase : endAddr base L<2^width n L)
    (hlogs : logBase+max 2 cap+1≤base)
    (haC : ∀ E v,a=some (E,v) → E.len≤2*L)
    (hD : ReadAt s base D.sym) (ha : WinnerAt s (winnerBase base L) a)
    (h28 : regVal s 28=D.len) (h31 : regVal s 31=spillBase base L) :
    let I := indexer minStart L D
    let M := fromDictionary (build (sampleRecords x y z))
    let cs := localCells D L I.capacity I.ids M
    let ps := representativePairs cs I.representatives
    let xs := pairs I.capacity cs
    let anchor := decide (L≤D.len) && CleanNearEvaluation.hasAnchor M D L aid
    CleanRAMPassesPairs.Inputs s (repsBase base L) ps.length (n/3) D.len →
    FlatMem s (repsBase base L) ps →
    FlatMem s (pairsBase base L) xs →
    LogMem (n:=n) (L:=L) (cap:=cap) s logBase (D.len::2::xs.map Prod.snd) →
    regVal s 23=(if anchor then 1 else 0) →
    ConfigMem s (spillBase base L) xs.length (pairsBase base L)
      logBase (n-2*(n/3)) D.len base (winnerBase base L) →
    ∃ u k, Runs CleanRAMPreparedEval.code s u k ∧
      WinnerAt u (winnerBase base L)
        (CleanStreamSelection.step (candidateScore (indexer minStart) M aid n L
          (tableLookup n L cap)) a D) ∧
      (∀ b : Word (width n L),Outside b (spillBase base L) 2 →
        Outside b (winnerBase base L) (2*L) → u.mem b=s.mem b) ∧
      u.bits=s.bits ∧ k≤400*L := by
  dsimp only
  intro hi hps hf hl h23 hcfg
  let I := indexer minStart L D
  let M := fromDictionary (build (sampleRecords x y z))
  let cs := localCells D L I.capacity I.ids M
  let ps := representativePairs cs I.representatives
  let xs := pairs I.capacity cs
  let anchor := decide (L≤D.len) && CleanNearEvaluation.hasAnchor M D L aid
  obtain ⟨hDcap,hpsLen,hxsLen,hp,hx⟩ := source_bounds L n t x y z D hL hnear
  have hfit : RAMScoreFits n L cap D.len xs :=
    score_widen (near_score_fits L n t cap x y z D hL hn hc hnear)
  obtain ⟨u,k,hu,hua,hum,hub,hk⟩ :=
    layout_runs s base logBase D a anchor ps xs hL hn hc (by omega)
      hh hDcap hpsLen hxsLen hp hx hfit hbase hlogs haC hD ha hi hps hf hl
      h23 h28 h31 hcfg
  have he : preparedScore anchor n D.len (n-2*(n/3)) (tableLookup n L cap) ps xs =
      candidateScore (indexer minStart) M aid n L (tableLookup n L cap) D :=
    preparedScore_eval M aid n L D I.capacity I.ids I.representatives _
  rw [he,select_step] at hua
  exact ⟨u,k,hu,hua,hum,hub,hk⟩

#print axioms actual_layout_runs

#print axioms source_bounds
#print axioms layout_runs
end AssemblyP1.CleanRAMNearLayout
