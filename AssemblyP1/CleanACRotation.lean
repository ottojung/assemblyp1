import AssemblyP1.CleanCircularMatcher
import AssemblyP1.CleanShortcutCompose

/-! The verified materialized fixed-alphabet matcher also handles the
full-length shortcut. Build one single-pattern trie for the first read,
then scan each remaining read as a doubled circle. This avoids a second
unverified string-search implementation. -/
namespace AssemblyP1.CleanACRotation
open SourceFaithfulIs ResearchQuestions PopulationReduction
open CleanFixedTrie CleanCircularMatcher CleanDictionaryMatcher CleanTrieHistogram
open CleanShortcutCompose CleanFullLength CleanTrieFlatten CleanACStream

variable {L : ℕ}

def anchorRecords (u : DNARead L) : List (Block × List (Fin 4)) :=
  [(.first,readWord u)]

def anchorMatcher (u : DNARead L) : Matcher :=
  fromDictionary (build (anchorRecords u))

theorem anchor_uniform (u : DNARead L) : ∀ p∈anchorRecords u,p.2.length=L := by
  intro p hp
  simp [anchorRecords] at hp
  rw [hp]
  simp

theorem anchor_lookup (u v : DNARead L) :
    (lookup (build (anchorRecords u)).root (readWord v)).isSome=true ↔ v=u := by
  rw [build_present]
  simp [anchorRecords,readWord_injective L |>.eq_iff,eq_comm]

def matchesRotation (hL : 0 < L) (m : Matcher) (v : DNARead L) : Bool :=
  (reportCircular m (readGenome hL v) L).any Option.isSome

theorem window_rotation (hL : 0 < L) (u v : DNARead L) :
    (∃ s : Fin L,(readGenome hL v).window L s=u) ↔ RotEquiv hL v u := by
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s.val,fun i => ?_⟩
    have h := congrFun hs i
    simpa [readGenome,Genome.window,Genome.cycl,Nat.add_comm] using h
  · rintro ⟨k,hk⟩
    refine ⟨⟨k%L,Nat.mod_lt _ hL⟩,?_⟩
    funext i
    have h := hk i
    change v ⟨(k%L+i.val)%L,_⟩=u i
    apply (congrArg v (Fin.ext ?_)).trans h
    change (k%L+i.val)%L=(i.val+k)%L
    rw [Nat.mod_add_mod,Nat.add_comm k i.val]

theorem matchesRotation_iff (hL : 0 < L) (u v : DNARead L) :
    matchesRotation hL (anchorMatcher u) v=true ↔ RotEquiv hL v u := by
  rw [←window_rotation hL u v]
  let D := readGenome hL v
  let rs := reportCircular (anchorMatcher u) D L
  have hlen : rs.length=L := reportCircular_length _ D L hL
  have hr (i : Fin L) :
      rs[i.val]! = lookup (build (anchorRecords u)).root (readWord (D.window L i)) :=
    reportCircular_at (anchorRecords u) L hL (anchor_uniform u) D i
  change rs.any Option.isSome=true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e,he,hp⟩
    obtain ⟨i,hi,hget⟩ := List.mem_iff_getElem.mp he
    let j : Fin L := ⟨i,by simpa [hlen] using hi⟩
    have hs := hr j
    rw [getElem!_pos rs i hi] at hs
    rw [hget] at hs
    exact ⟨j,(anchor_lookup u (D.window L j)).mp (hs ▸ hp)⟩
  · rintro ⟨s,hs⟩
    have hlt : s.val < rs.length := by rw [hlen]; exact s.isLt
    refine ⟨rs[s.val]!,?_,?_⟩
    · rw [getElem!_pos rs s.val hlt]
      exact List.getElem_mem hlt
    · rw [hr s]
      exact (anchor_lookup u _).mpr hs

def allRotate (hL : 0 < L) (u : DNARead L) {m : ℕ}
    (r : Fin m → DNARead L) : Bool :=
  let matcher := anchorMatcher u
  (List.ofFn r).all (matchesRotation hL matcher)

theorem allRotate_iff (hL : 0 < L) (u : DNARead L) {m : ℕ}
    (r : Fin m → DNARead L) :
    allRotate hL u r=true ↔ ∀ i,RotEquiv hL (r i) u := by
  unfold allRotate
  rw [List.all_eq_true]
  constructor
  · intro h i
    exact (matchesRotation_iff hL u (r i)).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro h v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact (matchesRotation_iff hL u _).mpr (h i)

def compose (hL : 0 < L) (m : ℕ)
    (base : (Fin (1+m) → DNARead L) → DNAGenome)
    (r : Fin (1+m) → DNARead L) : DNAGenome :=
  let u := r (Fin.castAdd m 0)
  if allRotate hL u (fun i : Fin m => r (Fin.natAdd 1 i)) then
    readGenome hL u
  else base r

theorem compose_eq (hL : 0 < L) (m : ℕ)
    (base : (Fin (1+m) → DNARead L) → DNAGenome)
    (r : Fin (1+m) → DNARead L) :
    compose hL m base r=composeSucc hL m base r := by
  classical
  unfold compose composeSucc
  dsimp only
  by_cases h : ∀ i : Fin m,RotEquiv hL (r (Fin.natAdd 1 i)) (r (Fin.castAdd m 0))
  · rw [ite_eq_left ((allRotate_iff _ _ _).mpr h),ite_eq_left h]
  · rw [ite_eq_right (fun hh => h ((allRotate_iff _ _ _).mp hh)),ite_eq_right h]

/-- Exact bounds on dictionary nodes and scanned symbols. All per-symbol
transitions use the verified materialized table's integer array lookup. -/
theorem anchor_nodes (u : DNARead L) :
    nodeCount (build (anchorRecords u)).root≤ L+1 := by
  simpa [anchorRecords] using nodeCount_build (anchorRecords u) L (anchor_uniform u)

theorem scan_symbols (hL : 0 < L) (v : DNARead L) :
    (circularText (readGenome hL v) L).length=2*L-1 := by
  simp [readGenome]
  omega

theorem scan_work (hL : 0 < L) (v : DNARead L) :
    scanVisits (circularText (readGenome hL v) L)≤4*L := by
  rw [scanVisits,scan_symbols]
  omega

#print axioms matchesRotation_iff
#print axioms allRotate_iff
#print axioms compose_eq
#print axioms scan_work
end AssemblyP1.CleanACRotation
