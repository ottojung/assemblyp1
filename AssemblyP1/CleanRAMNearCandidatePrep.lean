import AssemblyP1.CleanRAMNearCandidateReady

/-! From the actual placement controller to initialized local-item
evaluation. All candidate-specific arrays and register values are computed.
Shared header fields are constant across the near scan. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearCandidatePrep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMNearCandidateInit CleanRAMNearCandidateReturn
open CleanRAMNearCandidateData CleanRAMNearIndexLayout CleanRAMNearPrepare CleanRAMNearRegion
open CleanRAMNearPrepareSetup CleanRAMNearItemHeader
open CleanRAMStreamRows CleanRAMLocalItemsSource
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open CleanNearIndex CleanConcreteComposition CleanDictionaryMatcher ResearchQuestions
variable {w : ℕ}

structure SharedAt (s : State w) (base row term logs aid : ℕ) : Prop where
  rows : s.mem (encode w (base-12))=encode w row
  terminal : s.mem (encode w (base-11))=encode w term
  logTable : s.mem (encode w (base-10))=encode w logs
  anchor : s.mem (encode w (base-9))=encode w (aid+1)

def Frame (s t : State w) (base L : ℕ) : Prop :=
  ∀ x,Outside x (header base) 18 →
    Outside x (repIDBase base L) (workEnd base L-repIDBase base L) →
    x≠encode w (spillBase base L+9) → t.mem x=s.mem x

def code : Code := .seq CleanRAMNearCandidateInit.code
  (.seq CleanRAMNearCandidateData.code CleanRAMNearCandidateReady.code)

set_option maxHeartbeats 2000000 in
theorem prep_runs (s : State w) (base L row term logs aid n : ℕ) (D : DNAGenome) (m : Matcher)
    (hL : 1≤L) (hG : L≤D.len) (hh : D.len≤2*L)
    (hb : 32≤base) (hf : workEnd base L<2^w)
    (h11 : regVal s 11=base) (h13 : regVal s 13=L) (h14 : regVal s 14=D.len)
    (h20 : regVal s 20=n) (hshared : SharedAt s base row term logs aid)
    (hrows : RowsLay s.mem row m.rows.size m.rows) (hrow : row+5*m.rows.size≤ header base)
    (ht : term<2^w) (hl : logs<2^w) (ha : aid+1<2^w)
    (hD : ReadAt s base D.sym) :
    let I := indexer minStart L D
    ∃ t k ep,Runs code s t k ∧ k≤2827*D.len+102*L+1095 ∧
      ConfigAt t (CleanRAMNearPreparedCandidate.config n L base logs D) ∧
      CleanRAMLocalItems.Ready t ep (streamBase base L+(L-1)) (itemBase base L) D.len term aid false ∧
      (∀ r : Reg,r=24 ∨ r=25 ∨ r=26 ∨ r=27 → t.get r=s.get r) ∧
      indexBase base L≤ ep ∧ ep+D.len≤ indexLimit base L ∧
      IDsAt t ep (List.ofFn fun r=>(I.ids r).val) ∧
      IDsAt t (streamBase base L+(L-1)) (stateList m D L) ∧
      IDsAt t (repIDBase base L) I.representatives ∧
      Saved s t base ∧ t.mem (encode w (spillBase base L+9))=encode w (header base) ∧
      Frame s t base L ∧ t.bits=s.bits := by
  dsimp only
  let I := indexer minStart L D
  obtain ⟨hrep,hidx,hstream,hend⟩ := range_values base L
  have hstr : streamBase base L=indexLimit base L := rfl
  have hhead : header base=base-32 := rfl
  have hsp : spillBase base L=base+20*L := rfl
  obtain ⟨u,hu,hus,hu20,hu21,hu22,hu23,hu31,huf,hub⟩ :=
    init_runs s base L D.len h11 h13 h14 hb hL hf
  have hsave (a : ℕ) (ha : a< header base ∨ header base+18≤a) (haw : a<2^w) :
      u.mem (encode w a)=s.mem (encode w a) := huf _ (by unfold Outside; rwa [encode_exact _ _ haw])
  have huL : u.mem (encode w (base-29))=encode w L := by
    rw [saved_word s u base 3 13 hb (by decide) (by decide) hus]
    exact CleanRAMPlacement.get_of_regVal s 13 _ h13 (by omega)
  have hurows : RowsLay u.mem row m.rows.size m.rows := by
    apply rows_frame s u row m hrows
    intro i hi
    exact hsave _ (Or.inl (by omega)) (by omega)
  obtain ⟨v,j,ep,rp,hv,hj,hvr,hep,hepe,hve,hvs,hvrep,hvf,hvb⟩ :=
    data_runs u base L row D m hL hG hh hb hf hu20 hu21 hu22 hu23 hu31 huL
      (by rw [hsave _ (Or.inr (by omega)) (by omega),hshared.rows])
      hurows (by omega) (by intro i; have := i.isLt; rw [hsave _ (Or.inr (by omega)) (by omega)]; exact hD i)
  have hvbefore (a : ℕ) (ha : a< repIDBase base L) : v.mem (encode w a)=u.mem (encode w a) :=
    hvf _ (by unfold Outside; left; rw [encode_exact _ _ (by omega)]; exact ha)
  have hvheader : Header v base term logs aid n s := by
    constructor
    · rw [hvbefore _ (by omega),hsave _ (Or.inr (by omega)) (by omega),hshared.terminal]
    · rw [hvbefore _ (by omega),hsave _ (Or.inr (by omega)) (by omega),hshared.logTable]
    · rw [hvbefore _ (by omega),hsave _ (Or.inr (by omega)) (by omega),hshared.anchor]
    · rw [hvbefore _ (by omega),saved_word s u base 10 20 hb (by decide) (by decide) hus]
      exact CleanRAMPlacement.get_of_regVal s 20 _ h20 (h20 ▸ (s.get 20).isLt)
    · rw [hvbefore _ (by omega),saved_word s u base 14 24 hb (by decide) (by decide) hus]
    · rw [hvbefore _ (by omega),saved_word s u base 15 25 hb (by decide) (by decide) hus]
    · rw [hvbefore _ (by omega),saved_word s u base 16 26 hb (by decide) (by decide) hus]
    · rw [hvbefore _ (by omega),saved_word s u base 17 27 hb (by decide) (by decide) hus]
  obtain ⟨t,ht,htcfg,htr,htw,htret,htf,htb⟩ :=
    CleanRAMNearCandidateReady.ready_runs v s base L D.len ep rp I.capacity I.representatives.length term logs aid n
      hvr hvheader hb hL hf ht hl ha (h20 ▸ (s.get 20).isLt)
  have hretaddr : spillBase base L+9<2^w := by omega
  have hnotret (a : ℕ) (ha : a<2^w) (hne : a≠spillBase base L+9) :
      encode w a≠encode w (spillBase base L+9) := by
    intro he
    have hh := congrArg Fin.val he
    rw [encode_exact _ _ ha,encode_exact _ _ hretaddr] at hh
    exact hne hh
  refine ⟨t,1+173+(1+j+143),ep,Runs.seq hu (Runs.seq hv ht),by omega,htcfg,htr,htw,hep,hepe,?_,?_,?_,?_,htret,?_,htb.trans (hvb.trans hub)⟩
  · intro i hi
    have hi' : i<D.len := by simpa using hi
    rw [htf _ (hnotret _ (by omega) (by omega))]
    exact hve i hi
  · intro i hi
    have hi' : i<D.len := by rwa [stateList_length m D L (by omega)] at hi
    rw [htf _ (hnotret _ (by omega) (by omega))]
    exact hvs i hi
  · intro i hi
    have hR := indexer_rep_length minStart L D
    rw [htf _ (hnotret _ (by omega) (by omega))]
    exact hvrep i hi
  · intro i
    have hi := i.isLt
    change i.val<18 at hi
    rw [htf _ (hnotret _ (by omega) (by omega)),hvbefore _ (by omega)]
    exact hus i
  · intro x hx hy hz
    rw [htf _ hz,hvf _ hy,huf _ hx]

#print axioms prep_runs
end AssemblyP1.CleanRAMNearCandidatePrep
