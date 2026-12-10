import AssemblyP1.CleanRAMFlattenBody

/-! The actual FIFO loop. Termination is proved by the total number
of nodes in the pending subtrees, but the machine tests only its
integer queue count. The output agrees with source FIFO and hence
with breadth-first flattening. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFlattenLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanFixedTrie CleanTrieFlatten CleanTrieFIFO CleanACBuild
open CleanRAMFlattenLayout CleanRAMFlattenBody
open CleanRAMLocalHistogram

abbrev Mem (w : ℕ) := Word w → Word w

def code : Code := .loop 30 CleanRAMFlattenBody.code

theorem row_frame {w : ℕ} {s t : State w} {l : Layout w} {i k : ℕ}
    {r : Node×Option Entry} (hk : k < i) (hi : i≤l.cap)
    (hr : RowAt s l k r) (hf : PriorFrame s t l i) :
    RowAt t l k r := by
  have hraw := l.termOrder
  have hw := l.fits
  have hq := l.rawOrder
  have he (off : ℕ) (hoff : off<6) :
      t.mem (encode w (l.raw+6*k+off))=s.mem (encode w (l.raw+6*k+off)) := by
    apply hf
    left
    rw [encode_exact _ _ (by omega)]
    omega
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simpa using (he 0 (by decide)).trans hr.1.1
  · exact (he 1 (by decide)).trans hr.1.2
  · intro a
    have ha := a.isLt
    rw [Nat.add_assoc,he (2+a.val) (by omega)]
    simpa [Nat.add_assoc] using hr.2.1 a
  · intro a
    have ha := a.isLt
    rw [hf _ (by right; rw [encode_exact _ _ (by omega)]; omega)]
    exact hr.2.2 a

theorem rows_cons {w : ℕ} (s : State w) (l : Layout w) (i : ℕ)
    (r : Node×Option Entry) (rs : List (Node×Option Entry))
    (hr : RowAt s l i r) (ht : RowsAt s l (i+1) rs) :
    RowsAt s l i (r::rs) := by
  rintro ⟨k,hk⟩
  cases k with
  | zero => simpa using hr
  | succ k =>
    have h := ht ⟨k,by simpa using hk⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem loop_runs {w : ℕ} (s : State w) (m : Mem w) (l : Layout w)
    (i fuel : ℕ) (js : List (Job Entry))
    (hr : Ready s l i js.length) (hs : SourceAt s m l) (hjobs : JobsAt s m l i js)
    (hf : weight js≤fuel) (hcap : i+weight js<l.cap) :
    ∃ t k,Runs code s t k ∧ k≤213*weight js+1 ∧
      Ready t l (i+weight js) 0 ∧ SourceAt t m l ∧
      RowsAt t l i (fifo fuel js i) ∧ PriorFrame s t l i ∧
      GlobalFrame s t l ∧ t.bits=s.bits := by
  induction fuel generalizing s i js with
  | zero =>
    have hlen := CleanTrieTrace.nonempty_le_weight js (jobs_nonempty hjobs)
    have he : js=[] := List.length_eq_zero_iff.mp (by omega)
    subst js
    exact ⟨s,1,Runs.done hr.count,by simp,by simpa using hr,hs,
      fun k=>False.elim (by have := k.isLt; simp [fifo] at this),fun _ _=>rfl,fun _ _=>rfl,rfl⟩
  | succ fuel ih =>
    cases js with
    | nil =>
      exact ⟨s,1,Runs.done hr.count,by simp,by simpa using hr,hs,
        fun k=>False.elim (by have := k.isLt; simp [fifo] at this),fun _ _=>rfl,fun _ _=>rfl,rfl⟩
    | cons j js =>
      have hnon := jobs_nonempty hjobs
      have hj := hnon j (by simp)
      have hw := children_weight j i hj
      let pending := js++children j i
      have hweight : weight pending+1=weight (j::js) := by
        simp only [pending,weight_append,weight_cons]
        omega
      obtain ⟨u,ku,hu,hku,hur,hus,huj,hrow,hprior,hglobal,hub⟩ :=
        body_runs s m l i j js hr hs hjobs hcap
      obtain ⟨t,kt,ht,hkt,htr,hts,htrows,htprior,htglobal,htb⟩ :=
        ih u (i+1) pending hur hus huj (by omega) (by omega)
      have hrow' : RowAt t l i (row j i (i+1+js.length)) :=
        row_frame (i:=i+1) (k:=i) (by omega) (by omega) hrow htprior
      have hrows : RowsAt t l i (fifo (fuel+1) (j::js) i) := by
        simp only [fifo]
        have he : i+(j::js).length=i+1+js.length := by simp; omega
        rw [he]
        exact rows_cons t l i _ _ hrow' htrows
      have hgo : (s.get 30).val≠0 := by
        change regVal s 30≠0
        rw [hr.count]
        simp
      have htr' : Ready t l (i+weight (j::js)) 0 := by
        have he : i+1+weight pending=i+weight (j::js) := by omega
        rwa [he] at htr
      refine ⟨t,1+ku+kt,Runs.more hgo hu ht,by omega,htr',hts,hrows,?_,?_,htb.trans hub⟩
      · intro x hx
        exact (htprior x (by omega)).trans (hprior x hx)
      · intro x hx
        exact (htglobal x hx).trans (hglobal x hx)

#print axioms loop_runs
end AssemblyP1.CleanRAMFlattenLoop

