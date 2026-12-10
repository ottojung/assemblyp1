import AssemblyP1.CleanRAMNearCandidatePrep
import AssemblyP1.CleanRAMNearDriver

/-! Shared read-only tables and persistent winner for the near loop. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearInvariant
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMPlacement CleanRAMNearCandidateInit CleanRAMNearCandidatePrep
open CleanRAMNearCandidateData CleanRAMNearIndexLayout CleanRAMNearPreparedCandidate
open CleanRAMNearWinner CleanRAMNearRegion CleanRAMStreamRows
open CleanRAMNearDriver CleanRAMNearPairs CleanRAMNearAttempt
open CleanRAMCopy (Outside)
open CleanDictionaryMatcher CleanCappedScore CleanNearLengthScan
open ResearchQuestions
variable {n L cap : ℕ}

structure Invariant (base row term logs aid : ℕ) (M : Matcher)
    (s : State (width n L)) (a : Option (DNAGenome × ℤ)) : Prop where
  count : regVal s 20=n
  shared : SharedAt s base row term logs aid
  rows : RowsLay s.mem row M.rows.size M.rows
  terms : CleanRAMLocalItems.TerminalsAt s term M.terminal
  logTable : ∀ j ≤ max 2 cap,s.mem (encode _ (logs+j))=encode _ (tableLookup n L cap j)
  winner : WinnerAt s (winnerBase base L) a
  bounded : ∀ E v,a=some (E,v) → E.len≤2*L

theorem static_frame (base row term logs aid : ℕ) (M : Matcher)
    (s u : State (width n L)) (a : Option (DNAGenome × ℤ))
    (hb : 32≤base) (hrow : row+5*M.rows.size≤ header base)
    (hterm : term+4*M.terminal.size≤ header base)
    (hlogs : logs+max 2 cap+1≤ header base)
    (ha : Invariant (cap:=cap) base row term logs aid M s a)
    (hm : ∀ q, q< header base ∨ (base-12≤q ∧ q<base) → u.mem (encode _ q)=s.mem (encode _ q)) :
    SharedAt u base row term logs aid ∧ RowsLay u.mem row M.rows.size M.rows ∧
      CleanRAMLocalItems.TerminalsAt u term M.terminal ∧
      (∀ j ≤ max 2 cap,u.mem (encode _ (logs+j))=encode _ (tableLookup n L cap j)) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [hm _ (Or.inr (by omega))]; exact ha.shared.rows
  · rw [hm _ (Or.inr (by omega))]; exact ha.shared.terminal
  · rw [hm _ (Or.inr (by omega))]; exact ha.shared.logTable
  · rw [hm _ (Or.inr (by omega))]; exact ha.shared.anchor
  · exact rows_frame s u row M ha.rows (fun j hj=>hm _ (Or.inl (by omega)))
  · exact CleanRAMLocalItems.terminals_frame s u term M.terminal ha.terms (fun j hj=>hm _ (Or.inl (by omega)))
  · intro j hj
    rw [hm _ (Or.inl (by omega))]
    exact ha.logTable j hj

theorem frame (base row term logs aid : ℕ) (M : Matcher)
    (s u : State (width n L)) (a : Option (DNAGenome × ℤ))
    (hb : 32≤base) (hrow : row+5*M.rows.size≤ header base)
    (hterm : term+4*M.terminal.size≤ header base)
    (hlogs : logs+max 2 cap+1≤ header base)
    (ha : Invariant (cap:=cap) base row term logs aid M s a)
    (hm : ∀ q, q<base ∨ (winnerBase base L≤q ∧ q<winnerBase base L+2*L) →
      u.mem (encode _ q)=s.mem (encode _ q))
    (hr : u.get 20=s.get 20)
    (hw : ∀ r : Reg,r=24 ∨ r=25 ∨ r=26 ∨ r=27 → u.get r=s.get r) :
    Invariant (cap:=cap) base row term logs aid M u a := by
  have hhead : header base=base-32 := rfl
  obtain ⟨hs,hrows,ht,hlog⟩ := static_frame base row term logs aid M s u a hb hrow hterm hlogs ha
    (fun q hq=>hm q (Or.inl (by omega)))
  refine ⟨(congrArg Fin.val hr).trans ha.count,hs,hrows,ht,hlog,?_,ha.bounded⟩
  exact winner_frame s u _ (2*L) a ha.winner ha.bounded hw
    (fun i hi=>hm _ (Or.inr (by omega)))

theorem guard_stable (base row term logs aid : ℕ) (M : Matcher)
    (hb : 32≤base) (hrow : row+5*M.rows.size≤ header base)
    (hterm : term+4*M.terminal.size≤ header base)
    (hlogs : logs+max 2 cap+1≤ header base) :
    GuardStable (Invariant (n:=n) (L:=L) (cap:=cap) base row term logs aid M) := by
  intro s u a hm _ hr ha
  apply frame base row term logs aid M s u a hb hrow hterm hlogs ha
  · intro q _; rw [hm]
  · exact hr 20 (by unfold CleanRAMNearGuard.Untouched; decide)
  · intro r h; rcases h with rfl|rfl|rfl|rfl <;> exact hr _ (by unfold CleanRAMNearGuard.Untouched; decide)

theorem pair_stable (base row term logs aid : ℕ) (M : Matcher)
    (hb : 32≤base) (hrow : row+5*M.rows.size≤ header base)
    (hterm : term+4*M.terminal.size≤ header base)
    (hlogs : logs+max 2 cap+1≤ header base) :
    PairStable (Invariant (n:=n) (L:=L) (cap:=cap) base row term logs aid M) := by
  intro s u a hm _ hr ha
  apply frame base row term logs aid M s u a hb hrow hterm hlogs ha
  · intro q _; rw [hm]
  · exact hr 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro r h; rcases h with rfl|rfl|rfl|rfl <;>
      exact hr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem placement_stable (base row term logs aid : ℕ) (M : Matcher)
    (hb : 32≤base) (hrow : row+5*M.rows.size≤ header base)
    (hterm : term+4*M.terminal.size≤ header base)
    (hlogs : logs+max 2 cap+1≤ header base)
    (hf : workEnd base L<2^width n L) :
    PlacementStable (Invariant (n:=n) (L:=L) (cap:=cap) base row term logs aid M) base L := by
  intro s u a hm _ hr ha
  have hwin : winnerBase base L=base+2*L := rfl
  obtain ⟨_,_,_,hend⟩ := range_values base L
  apply frame base row term logs aid M s u a hb hrow hterm hlogs ha
  · intro q hq
    exact hm _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)
  · exact hr 20 (by decide)
  · intro r h; rcases h with rfl|rfl|rfl|rfl <;> exact hr _ (by decide)

end AssemblyP1.CleanRAMNearInvariant
