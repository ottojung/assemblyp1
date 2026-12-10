import AssemblyP1.CleanRAMLocalItems

/-! Source adapter: the real matcher states after the first L-1
symbols yield exactly the circular reports in the candidate evaluator.
The bounds on terminal IDs derive from the shared dictionary invariant.
No successful-sample event is needed. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLocalItemsSource
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMLocalItems CleanRAMLocalHistogram CleanCandidateHistogram
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open ResearchQuestions CleanFixedTrie CleanReadDictionary CleanDictionaryMatcher
open CleanCircularMatcher CleanACStream CleanACBuild CleanTrieFlatten
open CleanTrieContract CleanNearIndex CleanNearLengthScan CleanConcreteComposition
open CleanNearEvaluation

def stateList (m : Matcher) (D : DNAGenome) (L : ℕ) : List ℕ :=
  (statesFrom m.rows 0 (circularText D L)).drop (L-1)

theorem stateList_length (m : Matcher) (D : DNAGenome) (L : ℕ) (hL : 0<L) :
    (stateList m D L).length=D.len := by
  simp [stateList]
  have := D.len_pos
  omega

theorem report_eq (m : Matcher) (D : DNAGenome) (L : ℕ)
    (hm : m.rows.isEmpty=false) :
    reportCircular m D L=(stateList m D L).map (fun q => m.terminal[q]!) := by
  simp [reportCircular,CleanDictionaryMatcher.run,hm,matchesFrom_eq,stateList]

theorem state_members {N : ℕ} (rows : Array Row) (s : ℕ) (text : List Letter)
    (hs : s<N) (hr : ∀ i<N,∀ a : Letter,rows[i]!.go.get a<N) :
    ∀ q∈statesFrom rows s text,q<N := by
  induction text generalizing s with
  | nil => simp [statesFrom]
  | cons a as ih =>
    intro q hq
    have hnext := hr s hs a
    simp only [statesFrom,List.mem_cons] at hq
    rcases hq with he|he
    · rwa [he]
    · exact ih _ hnext q he

theorem actual_dictionary_bounds (n L : ℕ)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hn : 0<n) (hL : 2≤L) :
    let m := fromDictionary (build (sampleRecords x y z))
    m.rows.isEmpty=false ∧ m.rows.size=m.terminal.size ∧
      0 < m.terminal.size ∧
      (∀ i < m.rows.size,∀ a : Letter,m.rows[i]!.go.get a < m.rows.size) ∧
      (∀ q < m.terminal.size,payloadWord m.terminal[q]! ⟨0,by decide⟩<2^width n L) := by
  dsimp only
  let xs := sampleRecords x y z
  let d := build xs
  let m := fromDictionary d
  let N := nodeCount d.root
  have hxlen : xs.length=n := by
    simp [xs,sampleRecords]
    omega
  have hx : xs≠[] := by intro he; rw [he] at hxlen; simp at hxlen; omega
  have hr : nonempty d.root := CleanTrieLanguage.nonempty_build xs hx
  have hN : 0<N := hr
  have hrows : m.rows=buildRows (flatNodes d.root) N := CleanMatcherCorrect.fromDictionary_rows d
  have hterm : m.terminal=flatTerminal d.root := rfl
  have hsize : m.terminal.size=N := by rw [hterm]; simp [flatTerminal,N,flatten_count]
  have hrowsz : m.rows.size=N := by rw [hrows,buildRows_size]
  have hnotempty : m.rows.isEmpty=false := by
    cases he : m.rows.isEmpty with
    | false => rfl
    | true =>
      have hz := Array.isEmpty_iff_size_eq_zero.mp he
      omega
  have hrowgood := buildRows_correct (trieContract d.root hr) N le_rfl
  have hnext : d.next≤n := (CleanTrieHistogram.build_next_le xs).trans (by omega)
  have hwide : n+L+2<2^width n L :=
    widen (n:=n) (L:=L) (k:=1) (by decide)
      (by simpa using (CleanGuardWordBounds.power_bound n L hL).1)
  change m.rows.isEmpty=false ∧ m.rows.size=m.terminal.size ∧ 0 < m.terminal.size ∧
    (∀ i < m.rows.size,∀ a : Letter,m.rows[i]!.go.get a < m.rows.size) ∧
    (∀ q < m.terminal.size,payloadWord m.terminal[q]! ⟨0,by decide⟩<2^width n L)
  refine ⟨hnotempty,hrowsz.trans hsize.symm,by omega,?_,?_⟩
  · intro i hi a
    rw [hrows,buildRows_size]
    exact ((hrowgood i (by omega)).2.2.2 a).1
  · intro q hq
    have hlookup : m.terminal[q]! = lookup d.root (CleanTrieContract.path (CleanTrieContract.trace d.root) q) := by
      rw [hterm]
      exact flatTerminal_eq d.root hr q (by omega)
    cases he : m.terminal[q]! with
    | none => simp [payloadWord]
    | some e =>
      have he' : lookup d.root (CleanTrieContract.path (CleanTrieContract.trace d.root) q)=some e :=
        hlookup.symm.trans he
      have hi := (build_valid xs).1 _ _ he'
      change e.id<d.next at hi
      simp [payloadWord]
      omega

/-- Exact source item list and anchor flag are obtained from the
zip of already-produced class IDs and the shifted stream state IDs. -/
theorem source_zip (m : Matcher) (D : DNAGenome) (L K aid : ℕ)
    (ids : Fin D.len → Fin K) (hL : 0<L) (hm : m.rows.isEmpty=false) :
    let cs := List.ofFn (fun r => (ids r).val)
    let ss := stateList m D L
    let zs := cs.zip ss
    zs.length=D.len ∧ zs.map Prod.fst=cs ∧ zs.map Prod.snd=ss ∧
      materialized m.terminal zs=CleanCandidateLocalScore.items D L K ids m ∧
      (zs.any fun e => hit aid m.terminal[e.2]!)=hasAnchor m D L aid := by
  dsimp only
  let cs := List.ofFn (fun r => (ids r).val)
  let ss := stateList m D L
  let zs := cs.zip ss
  have hcs : cs.length=D.len := List.length_ofFn
  have hss : ss.length=D.len := stateList_length m D L hL
  have hz : zs.length=D.len := by simp [zs,hcs,hss]
  have hfst : zs.map Prod.fst=cs := List.map_fst_zip (by omega)
  have hsnd : zs.map Prod.snd=ss := List.map_snd_zip (by omega)
  refine ⟨hz,hfst,hsnd,?_,?_⟩
  · unfold CleanCandidateLocalScore.items
    rw [report_eq m D L hm]
    change materialized m.terminal (cs.zip ss)=cs.zip (ss.map fun q=>m.terminal[q]!)
    rw [List.zip_map_right]
    rfl
  · unfold hasAnchor
    rw [report_eq m D L hm]
    change (zs.any fun e => hit aid m.terminal[e.2]!)=(ss.map (fun q=>m.terminal[q]!)).any (hit aid)
    rw [←hsnd]
    simp [Function.comp_def]

theorem actual_items_runs {n L t : ℕ}
    (s : State (width n L)) (classPtr statePtr dst base aid : ℕ) (D : DNAGenome)
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : L≤n) (hD : D∈nearList L n t x) :
    let I := indexer minStart L D
    let M := fromDictionary (build (sampleRecords x y z))
    let cs := List.ofFn (fun r => (I.ids r).val)
    let ss := stateList M D L
    Ready s classPtr statePtr dst D.len base aid false →
    classPtr+D.len<2^width n L →
    statePtr+D.len<2^width n L →
    dst+5*D.len<2^width n L →
    base+4*M.terminal.size<2^width n L →
    (classPtr+D.len ≤ dst ∨ dst+5*D.len ≤ classPtr) →
    (statePtr+D.len ≤ dst ∨ dst+5*D.len ≤ statePtr) →
    (base+4*M.terminal.size ≤ dst ∨ dst+5*D.len ≤ base) →
    IDsAt s classPtr cs → IDsAt s statePtr ss → TerminalsAt s base M.terminal →
    ∃ u k,Runs CleanRAMLocalItems.code s u k ∧ k≤171*L ∧
      ItemsAt u dst (CleanCandidateLocalScore.items D L I.capacity I.ids M) ∧
      regVal u 23=(if decide (L≤D.len) && hasAnchor M D L aid then 1 else 0) ∧
      (∀ a : Word (width n L),Outside a dst (5*D.len) → u.mem a=s.mem a) ∧ u.bits=s.bits := by
  dsimp only
  intro hr hp hs hd hb hdi hds hdb hcs hss hterm
  let I := indexer minStart L D
  let M := fromDictionary (build (sampleRecords x y z))
  let cs := List.ofFn (fun r => (I.ids r).val)
  let ss := stateList M D L
  let zs := cs.zip ss
  obtain ⟨hempty,hsize,hpos,hrows,hfit⟩ := actual_dictionary_bounds n L x y z (by omega) hL
  change M.rows.isEmpty=false at hempty
  change M.rows.size=M.terminal.size at hsize
  change 0 < M.terminal.size at hpos
  change ∀ i < M.rows.size,∀ a : Letter,M.rows[i]!.go.get a < M.rows.size at hrows
  change ∀ q < M.terminal.size,payloadWord M.terminal[q]! ⟨0,by decide⟩<2^width n L at hfit
  obtain ⟨hlen,hfst,hsnd,he,hanchor⟩ := source_zip M D L I.capacity aid I.ids (by omega) hempty
  change zs.length=D.len at hlen
  change zs.map Prod.fst=cs at hfst
  change zs.map Prod.snd=ss at hsnd
  change materialized M.terminal zs=_ at he
  change (zs.any fun e => hit aid M.terminal[e.2]!)=hasAnchor M D L aid at hanchor
  have hvalid : ∀ e∈zs,e.2 < M.terminal.size := by
    intro e hmem
    have hmem' : e.2∈ss := by rw [←hsnd]; exact List.mem_map_of_mem hmem
    have hall := state_members M.rows 0 (circularText D L) (by omega) hrows
    have hwhole : e.2∈statesFrom M.rows 0 (circularText D L) :=
      List.mem_of_mem_drop hmem'
    rw [←hsize]
    exact hall _ hwhole
  obtain ⟨u,hu,hur,hum,huf,hub⟩ := loop_runs s classPtr statePtr dst base aid false zs M.terminal
    (by rw [hlen]; exact hr) (by rw [hlen]; exact hp) (by rw [hlen]; exact hs)
    (by rw [hlen]; exact hd) hb (by rw [hlen]; exact hdi) (by rw [hlen]; exact hds)
    (by rw [hlen]; exact hdb) hvalid hfit (by rw [hfst]; exact hcs)
    (by rw [hsnd]; exact hss) hterm
  have hheight := nearList_cap L n t x D hD
  have hhalf := CleanLinearRuntime.nearRmax_le_half L n t
  have hLG : L≤D.len := (nearList_length_gt L n t x D hD).le
  refine ⟨u,_,hu,by rw [hlen]; omega,?_,?_,?_,hub⟩
  · rw [he] at hum
    exact hum
  · have h := hur.anchor
    rw [hanchor] at h
    simpa [hLG] using h
  · rw [hlen] at huf
    exact huf

#print axioms actual_dictionary_bounds
#print axioms source_zip
#print axioms actual_items_runs
end AssemblyP1.CleanRAMLocalItemsSource
