import AssemblyP1.CleanRAMFlattenLayout

/-! Semantic composition of the four fixed child-enqueue operations.
Pending jobs refer to the immutable source trie. Earlier raw rows
and terminal payloads are not touched. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFlattenLetters
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanFixedTrie CleanTrieFlatten CleanTrieFIFO CleanACBuild
open CleanRAMTrieLookup CleanRAMFlattenChild CleanRAMFlattenLayout
open CleanRAMACTransition (childWord)

abbrev Mem (w : ℕ) := Word w → Word w

def FieldsAt {w : ℕ} (s : State w) (l : Layout w) (i start : ℕ)
    (j : Job Entry) (k : ℕ) : Prop :=
  ∀ a : Fin 4,a.val<k →
    s.mem (encode w (l.raw+6*i+2+a.val))=
      encode w (childWord ((row j i start).1.child.get a))

def BeforeFrame {w : ℕ} (s t : State w) (l : Layout w) (i : ℕ) : Prop :=
  ∀ x : Word w,(l.raw≤x.val ∧ x.val<l.raw+6*i) ∨ l.term≤x.val → t.mem x=s.mem x

theorem one_shape (j : Job Entry) (i : ℕ) (a : Fin 4) :
    oneChild j.tree i a=if nodeCount (child j.tree a)=0 then []
      else [⟨child j.tree a,i,a⟩] := by
  cases he : child j.tree a <;> simp [oneChild,he,nodeCount]

theorem before_le (j : Job Entry) (i : ℕ) (a : Fin 4) :
    (before j i a).length≤(children j i).length := by
  fin_cases a <;> simp [before,children]

theorem before_step (j : Job Entry) (i : ℕ) (a : Fin 3) :
    before j i (Fin.castSucc a)++oneChild j.tree i (Fin.castSucc a)=
      before j i ⟨a.val+1,by have := a.isLt; omega⟩ := by
  fin_cases a <;> rfl

theorem before_last (j : Job Entry) (i : ℕ) :
    before j i 3++oneChild j.tree i 3=children j i := rfl

theorem jobs_append_single {w : ℕ} (s : State w) (m : Mem w) (l : Layout w) (i : ℕ)
    (js : List (Job Entry)) (j : Job Entry)
    (h : JobsAt s m l i js) (hj : JobAt s m l (i+js.length) j) :
    JobsAt s m l i (js++[j]) := by
  intro k
  have hk : k.val<js.length+1 := by simpa using k.isLt
  by_cases hlt : k.val<js.length
  · have hh := h ⟨k.val,hlt⟩
    change JobAt s m l (i+k.val) (js++[j])[k.val]
    rw [List.getElem_append_left hlt]
    exact hh
  · have he : k.val=js.length := by omega
    change JobAt s m l (i+k.val) (js++[j])[k.val]
    rw [List.getElem_append_right (by omega)]
    have hv : ([j] : List (Job Entry))[k.val-js.length]'(by simp; omega) = j := by
      simp [List.getElem_singleton]
    rw [hv,he]
    exact hj

theorem before_frame {w : ℕ} {s t : State w} {l : Layout w}
    {i next c : ℕ} {a : Fin 4} (hi : i<next) (hn : next<l.cap)
    (hm : t.mem=outputMemory s.mem l.queue l.raw i next c a) :
    BeforeFrame s t l i := by
  intro x hx
  have hr := l.rawOrder
  have ht := l.termOrder
  have ha := a.isLt
  rw [hm,mem_other s.mem l i next c a hi hn _ (by omega) (by omega) (by omega) (by omega)]

theorem letter_runs {w : ℕ} (s : State w) (m : Mem w) (l : Layout w)
    (i p : ℕ) (j : Job Entry) (js : List (Job Entry)) (a : Fin 4)
    (hj : SourceJob m l p j) (hs : SourceAt s m l)
    (hcur : JobAt s m l i j)
    (hjobs : JobsAt s m l (i+1) (js++before j i a))
    (hfields : FieldsAt s l i (i+1+js.length) j a.val)
    (hcap : i+1+js.length+(children j i).length<l.cap)
    (hr : Ready s l.queue l.raw i p (l.term+4*i)
      (i+1+js.length+(before j i a).length)) :
    let start := i+1+js.length
    let next := start+(before j i a).length
    let pending := js++before j i a++oneChild j.tree i a
    ∃ t k,Runs (code a) s t k ∧ k≤32 ∧
      Ready t l.queue l.raw i p (l.term+4*i) (next+(oneChild j.tree i a).length) ∧
      SourceAt t m l ∧ JobAt t m l i j ∧ JobsAt t m l (i+1) pending ∧
      FieldsAt t l i start j (a.val+1) ∧
      BeforeFrame s t l i ∧ GlobalFrame s t l ∧ t.bits=s.bits := by
  dsimp only
  let start := i+1+js.length
  let next := start+(before j i a).length
  let pending := js++before j i a
  have hn : i<next := by dsimp [next,start]; omega
  have hb := before_le j i a
  have hcap' : next<l.cap := by dsimp [next,start]; omega
  have hq := l.rawOrder
  have hraw := l.termOrder
  have hw := l.fits
  have hsrc := source_job_region hj
  have hp := nonnull_node m p j.tree hj.tree hj.nonnull
  have hnext : next=i+1+pending.length := by simp [next,start,pending,Nat.add_assoc]
  obtain ⟨t,k,ht,hk,htr,hm,htb⟩ :=
    child_runs s l.queue l.raw i p (l.term+4*i) next a hr hn (by omega) (by omega) hp
  have he := source_cell hs hj a
  rw [he] at hm htr
  let c := cell m (p+a.val)
  have hc : c=0 ↔ nodeCount (child j.tree a)=0 := source_child_empty hj a
  have hcur' := old_job hn hcap' hn hcur hm
  have hsrc' := old_source hn hcap' hs hm
  have hframe := before_frame hn hcap' hm
  have hglobal := child_global_frame hn hcap' hm
  have hold : JobsAt t m l (i+1) pending := by
    intro b
    have hlt := b.isLt
    exact old_job hn hcap' (by omega) (hjobs b) hm
  have hnew : JobsAt t m l (i+1) (pending++oneChild j.tree i a) := by
    rw [one_shape]
    by_cases hz : c=0
    · rw [ite_eq_left (hc.mp hz),List.append_nil]
      exact hold
    · rw [ite_eq_right (fun he=>hz (hc.mpr he))]
      apply jobs_append_single _ _ _ _ _ _ hold
      rw [←hnext]
      exact new_job s t m l i next p a j hn hcap' hj hz hm
  have hntr : Ready t l.queue l.raw i p (l.term+4*i) (next+(oneChild j.tree i a).length) := by
    rw [one_shape]
    by_cases hz : c=0
    · rw [ite_eq_left (hc.mp hz)]
      simpa [c,hz] using htr
    · rw [ite_eq_right (fun he=>hz (hc.mpr he))]
      simpa [c,hz] using htr
  have hfields' : FieldsAt t l i start j (a.val+1) := by
    intro b hb'
    have ha := a.isLt
    have hbb := b.isLt
    by_cases hz : b=a
    · subst b
      rw [hm,field_written,row_child_formula]
      by_cases hz' : c=0
      · rw [ite_eq_left (hc.mp hz')]
        simp [childWord,c,hz']
      · rw [ite_eq_right (fun he=>hz' (hc.mpr he))]
        simp [childWord,c,hz',next]
    · have hneq : b.val≠a.val := fun he=>hz (Fin.ext he)
      have hbval : b.val<a.val := by omega
      rw [hm,mem_other s.mem l i next c a hn hcap' _]
      · exact hfields b hbval
      all_goals rw [encode_exact _ _ (by omega)]; omega
  exact ⟨t,k,ht,hk,hntr,hsrc',hcur',hnew,hfields',hframe,hglobal,htb⟩

def allCode : Code := .seq (code 0) (.seq (code 1) (.seq (code 2) (code 3)))

theorem all_runs {w : ℕ} (s : State w) (m : Mem w) (l : Layout w)
    (i p : ℕ) (j : Job Entry) (js : List (Job Entry))
    (hj : SourceJob m l p j) (hs : SourceAt s m l)
    (hcur : JobAt s m l i j)
    (hjobs : JobsAt s m l (i+1) js)
    (hcap : i+1+js.length+(children j i).length<l.cap)
    (hr : Ready s l.queue l.raw i p (l.term+4*i) (i+1+js.length)) :
    ∃ t k,Runs allCode s t k ∧ k≤131 ∧
      Ready t l.queue l.raw i p (l.term+4*i) (i+1+js.length+(children j i).length) ∧
      SourceAt t m l ∧ JobAt t m l i j ∧ JobsAt t m l (i+1) (js++children j i) ∧
      FieldsAt t l i (i+1+js.length) j 4 ∧
      BeforeFrame s t l i ∧ GlobalFrame s t l ∧ t.bits=s.bits := by
  obtain ⟨u,k0,hu,hk0,hur,hus,huc,huj,huf,hux,hug,hub⟩ :=
    letter_runs s m l i p j js 0 hj hs hcur
      (by simpa [before_zero] using hjobs) (by intro a ha; omega) hcap
      (by simpa [before_zero] using hr)
  obtain ⟨v,k1,hv,hk1,hvr,hvs,hvc,hvj,hvf,hvx,hvg,hvb⟩ :=
    letter_runs u m l i p j js 1 hj hus huc
      (by simpa [before_zero,before_one] using huj) huf hcap
      (by simpa [before_zero,before_one] using hur)
  obtain ⟨z,k2,hz,hk2,hzr,hzs,hzc,hzj,hzf,hzx,hzg,hzb⟩ :=
    letter_runs v m l i p j js 2 hj hvs hvc
      (by simpa [before_one,before_two,List.append_assoc] using hvj) hvf hcap
      (by simpa [before_one,before_two,List.length_append,Nat.add_assoc] using hvr)
  obtain ⟨t,k3,ht,hk3,htr,hts,htc,htj,htf,htx,htg,htb⟩ :=
    letter_runs z m l i p j js 3 hj hzs hzc
      (by simpa [before_two,before_three,List.append_assoc] using hzj) hzf hcap
      (by simpa [before_two,before_three,List.length_append,Nat.add_assoc] using hzr)
  refine ⟨t,_,Runs.seq hu (Runs.seq hv (Runs.seq hz ht)),by omega,?_,hts,htc,?_,htf,
    fun x hx=>(htx x hx).trans ((hzx x hx).trans ((hvx x hx).trans (hux x hx))),
    fun x hx=>(htg x hx).trans ((hzg x hx).trans ((hvg x hx).trans (hug x hx))),
    htb.trans (hzb.trans (hvb.trans hub))⟩
  · simpa [before_three,children,List.length_append,Nat.add_assoc] using htr
  · simpa [before_three,children,List.append_assoc] using htj

#print axioms letter_runs
#print axioms all_runs
end AssemblyP1.CleanRAMFlattenLetters

