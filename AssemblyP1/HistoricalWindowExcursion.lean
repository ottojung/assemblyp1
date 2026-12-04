import AssemblyP1.HistoricalFeasibilityIngredients
import AssemblyP1.BBTMaximalExtension

/-! Window-level reduction of the historical support-feasibility proof.
Rather than constructing a separate contracted graph, use the two maximal
repeat copies at a selected-to-omitted boundary and separate their gaps. -/
namespace AssemblyP1.HistoricalWindowExcursion

open SourceFaithfulIs HistoricalCovers HistoricalSharedEndpoint
open HistoricalFeasibilityIngredients Finset

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem advance_period (S : Genome α) (t : Fin S.len) :
    advance S t S.len = t := by
  apply Fin.ext
  simp [advance, Nat.mod_eq_of_lt t.isLt]

omit [DecidableEq α] in
theorem advance_offset_inj (S : Genome α) (t : Fin S.len) {i j : ℕ}
    (hi : i < S.len) (hj : j < S.len)
    (he : advance S t i = advance S t j) : i = j := by
  have h : t.val+i ≡ t.val+j [MOD S.len] := congrArg Fin.val he
  have h' := Nat.ModEq.add_left_cancel' t.val h
  simpa [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using h'

omit [DecidableEq α] in
theorem advance_distance (S : Genome α) (a b : Fin S.len) :
    advance S a (distance S a b) = b := by
  apply Fin.ext
  change (a.val+(b.val+S.len-a.val)%S.len)%S.len = b.val
  rw [Nat.add_mod_mod]
  have he : a.val+(b.val+S.len-a.val) = b.val+S.len := by omega
  rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt b.isLt]

omit [DecidableEq α] in
theorem distance_lt (S : Genome α) (a b : Fin S.len) :
    distance S a b < S.len := Nat.mod_lt _ S.len_pos

omit [DecidableEq α] in
theorem distance_advance (S : Genome α) (t : Fin S.len) {i : ℕ}
    (hi : i < S.len) : distance S t (advance S t i) = i :=
  advance_offset_inj S t (distance_lt _ _ _) hi (advance_distance _ _ _)

def prev (S : Genome α) (a : Fin S.len) : Fin S.len :=
  advance S a (S.len-1)

omit [DecidableEq α] in
theorem advance_prev_one (S : Genome α) (a : Fin S.len) :
    advance S (prev S a) 1 = a := by
  unfold prev
  rw [advance_add,show S.len-1+1=S.len by have := S.len_pos; omega,advance_period]

theorem preceding_eq_sym_prev (S : Genome α) (a : Fin S.len) :
    S.Preceding a = S.sym (prev S a) := by
  unfold Genome.Preceding Genome.cycl prev advance
  apply congrArg S.sym
  apply Fin.ext
  change (a.val+S.len-1)%S.len = (a.val+(S.len-1))%S.len
  rw [Nat.add_sub_assoc (by have := S.len_pos; omega)]

theorem following_eq_sym_advance (S : Genome α) (a : Fin S.len) (e : ℕ) :
    S.Following e a = S.sym (advance S a e) := rfl

theorem agree_mono (S : Genome α) {e f : ℕ} {a b : Fin S.len}
    (hf : f ≤ e) (h : S.Agree e a b) : S.Agree f a b :=
  fun k => h ⟨k.val,lt_of_lt_of_le k.isLt hf⟩

theorem agree_shift (S : Genome α) {e f : ℕ} {a b : Fin S.len} (j : ℕ)
    (hf : j+f ≤ e) (h : S.Agree e a b) :
    S.Agree f (advance S a j) (advance S b j) := by
  intro k
  rw [window_advance,window_advance]
  have hh := h ⟨j+k.val,by omega⟩
  unfold Genome.window at hh
  simpa [Nat.add_assoc] using hh

theorem agree_prepend (S : Genome α) (a b : Fin S.len) (e : ℕ)
    (h : S.Agree e a b) (hp : S.Preceding a = S.Preceding b) :
    S.Agree (e+1) (prev S a) (prev S b) := by
  intro k
  by_cases hz : k.val = 0
  · rw [preceding_eq_sym_prev,preceding_eq_sym_prev] at hp
    unfold Genome.window Genome.cycl
    simp [hz,Nat.mod_eq_of_lt (prev S a).isLt,Nat.mod_eq_of_lt (prev S b).isLt,hp]
  · have hk : k.val = 1+(k.val-1) := by omega
    have ha := window_advance S (prev S a) 1 e ⟨k.val-1,by omega⟩
    have hb := window_advance S (prev S b) 1 e ⟨k.val-1,by omega⟩
    rw [advance_prev_one] at ha hb
    have hh := h ⟨k.val-1,by omega⟩
    unfold Genome.window
    rw [ha,hb] at hh
    change S.cycl ((prev S a).val+1+(k.val-1)) =
      S.cycl ((prev S b).val+1+(k.val-1)) at hh
    convert hh using 1 <;> congr 1 <;> omega

theorem following_prepend (S : Genome α) (a : Fin S.len) (e : ℕ) :
    S.Following (e+1) (prev S a) = S.Following e a := by
  rw [following_eq_sym_advance,following_eq_sym_advance,
    show e+1=1+e by omega,← advance_add,advance_prev_one]

theorem full_agreement_forces_following (S : Genome α) (a b : Fin S.len)
    (h : S.Agree S.len a b) :
    S.Following S.len a = S.Following S.len b := by
  rw [following_eq_sym_advance,following_eq_sym_advance,advance_period,advance_period]
  have hh := h ⟨0,S.len_pos⟩
  simpa [Genome.window,Genome.cycl,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using hh

/-- Backward extension of a repeated window with unequal following
symbols. Termination is forced by the full-turn agreement obstruction. -/
theorem maximal_repeat_ending (S : Genome α) (a b : Fin S.len) (K : ℕ)
    (hK : 0 < K) (hKG : K < S.len) (hab : a ≠ b)
    (hA : S.Agree K a b) (hF : S.Following K a ≠ S.Following K b) :
    ∃ t u : Fin S.len, ∃ r : ℕ,
      S.IsRepeat (K+r) t u ∧ advance S t r = a ∧ advance S u r = b := by
  by_cases hp : S.Preceding a = S.Preceding b
  · have hA' := agree_prepend S a b K hA hp
    have hF' : S.Following (K+1) (prev S a) ≠ S.Following (K+1) (prev S b) := by
      rw [following_prepend,following_prepend]
      exact hF
    have hK' : K+1 < S.len := by
      by_contra! hn
      have he : K+1=S.len := by omega
      rw [he] at hA' hF'
      exact hF' (full_agreement_forces_following _ _ _ hA')
    have hne : prev S a ≠ prev S b := by
      intro he
      apply hab
      exact advance_injective S (S.len-1) he
    obtain ⟨t,u,r,hr,hta,hub⟩ := maximal_repeat_ending S (prev S a) (prev S b)
      (K+1) (by omega) hK' hne hA' hF'
    refine ⟨t,u,r+1,?_,?_,?_⟩
    · convert hr using 1; omega
    · rw [← advance_add,hta,advance_prev_one]
    · rw [← advance_add,hub,advance_prev_one]
  · refine ⟨a,b,0,?_,advance_zero _ _,advance_zero _ _⟩
    simpa using (show S.IsRepeat K a b from ⟨hK,hKG,hab,hA,hp,hF⟩)
termination_by S.len-K

/-- Three distinct occurrences of any overlap window are forbidden. -/
theorem window_at_most_two (S : Genome α) (L : ℕ) (W : Finset (Fin L → α))
    (hf : Feasible S L W) (hL : 2 ≤ L) (hLS : L ≤ S.len)
    (a b c : Fin S.len) (hab : S.window (L-1) a = S.window (L-1) b)
    (hbc : S.window (L-1) b = S.window (L-1) c) :
    a=b ∨ a=c ∨ b=c := by
  by_contra! h
  have ht : IsTripleOccurrence S (L-1) a b c :=
    ⟨by omega,by omega,h.1,h.2.1,h.2.2,congrFun hab,congrFun (hab.trans hbc),congrFun hbc⟩
  have hbound := triple_length_bound S L W hf ⟨L-1,by omega⟩ a b c ht
  change L-1+2 ≤ L at hbound
  omega

/-- A maximal pair of long repeated copies has disjoint intervals of
overlap-window starts. -/
theorem maximal_repeat_disjoint_forward (S : Genome α) (L : ℕ)
    (W : Finset (Fin L → α)) (hf : Feasible S L W) (hL : 2 ≤ L) (hLS : L ≤ S.len)
    (t : Fin S.len) (d r : ℕ) (hd : 0 < d) (hdG : d < S.len)
    (hrep : S.IsRepeat (L-1+r) t (advance S t d)) : r < d := by
  by_contra! hrd
  have hhalf := maximal_repeat_not_half_turn S t d (L-1+r) hd (by omega) hrep
  have hA := agree_mono S (show d+(L-1) ≤ L-1+r by omega) hrep.2.2.2.1
  have htri := overlapping_pair_triple S t d (L-1) hd hdG hhalf (by omega) (by omega) hA
  have hbound := triple_length_bound S L W hf ⟨L-1,by omega⟩ _ _ _ htri
  change L-1+2 ≤ L at hbound
  omega

open OrientedRigidity

def lab (S : Genome α) (L : ℕ) (t : Fin S.len) (i : ℕ) : Fin (L-1) → α :=
  S.window (L-1) (advance S t i)

def edge (S : Genome α) (L : ℕ) (t : Fin S.len) (i : ℕ) : Fin L → α :=
  S.window L (advance S t i)

theorem lab_of_edge (S : Genome α) (L : ℕ) (t : Fin S.len) (i : ℕ) :
    winPrefix (edge S L t i) = lab S L t i := by
  funext k
  rfl

theorem lab_next_of_edge (S : Genome α) (L : ℕ) (t : Fin S.len) (i : ℕ) :
    winSuffix (edge S L t i) = lab S L t (i+1) := by
  funext k
  change S.window L (advance S t i) ⟨k.val+1,by have := k.isLt; omega⟩ =
    S.window (L-1) (advance S t (i+1)) k
  rw [window_advance S t i,window_advance S t (i+1)]
  change S.cycl (t.val+i+(k.val+1)) = S.cycl (t.val+(i+1)+k.val)
  congr 1
  omega

theorem lab_at_most_two (S : Genome α) (L : ℕ) (W : Finset (Fin L → α))
    (hf : Feasible S L W) (hL : 2 ≤ L) (hLS : L ≤ S.len) (t : Fin S.len)
    (i j k : ℕ) (hi : i < S.len) (hj : j < S.len) (hk : k < S.len)
    (hij : lab S L t i = lab S L t j) (hjk : lab S L t j = lab S L t k) :
    i=j ∨ i=k ∨ j=k := by
  rcases window_at_most_two S L W hf hL hLS _ _ _ hij hjk with h | h | h
  · exact Or.inl (advance_offset_inj S t hi hj h)
  · exact Or.inr (Or.inl (advance_offset_inj S t hi hk h))
  · exact Or.inr (Or.inr (advance_offset_inj S t hj hk h))

theorem repeat_label_pair (S : Genome α) (L : ℕ) (t : Fin S.len) (d r j : ℕ)
    (hj : j ≤ r) (hrep : S.IsRepeat (L-1+r) t (advance S t d)) :
    lab S L t j = lab S L t (d+j) := by
  have hh := agree_shift S j (show j+(L-1) ≤ L-1+r by omega) hrep.2.2.2.1
  rw [advance_add] at hh
  exact funext hh

theorem repeat_end_edge_ne (S : Genome α) (L : ℕ) (hL : 2 ≤ L)
    (t : Fin S.len) (d r : ℕ)
    (hrep : S.IsRepeat (L-1+r) t (advance S t d)) :
    edge S L t r ≠ edge S L t (d+r) := by
  intro he
  have hh := congrFun he (⟨L-1,by omega⟩ : Fin L)
  unfold edge at hh
  rw [window_advance,window_advance] at hh
  apply hrep.2.2.2.2.2
  unfold Genome.Following
  have heq : S.cycl ((advance S t d).val+(L-1+r)) =
      S.cycl (t.val+d+(L-1+r)) := by
    exact window_advance S t d (L+r) ⟨L-1+r,by omega⟩
  rw [heq]
  change S.cycl (t.val+r+(L-1)) = S.cycl (t.val+(d+r)+(L-1)) at hh
  convert hh using 1 <;> congr 1 <;> omega

omit [DecidableEq α] in
theorem prev_advance_succ (S : Genome α) (t : Fin S.len) (i : ℕ) :
    prev S (advance S t (i+1)) = advance S t i := by
  apply advance_injective S 1
  change advance S (prev S (advance S t (i+1))) 1 = advance S (advance S t i) 1
  rw [advance_prev_one,advance_add]

/-- Equal overlap labels and equal preceding bases imply equal full
read types one start earlier. -/
theorem edge_prev_eq (S : Genome α) (L : ℕ) (hL : 2 ≤ L)
    (t : Fin S.len) (i j : ℕ)
    (h : lab S L t (i+1) = lab S L t (j+1))
    (hp : S.Preceding (advance S t (i+1)) =
      S.Preceding (advance S t (j+1))) :
    edge S L t i = edge S L t j := by
  have hh := agree_prepend S _ _ (L-1) (congrFun h) hp
  rw [prev_advance_succ,prev_advance_succ,show L-1+1=L by omega] at hh
  exact funext hh

/-- There is no overlap label shared by the two open gaps between the
copies of a long maximal repeat. A putative shared pair extends left
within the gaps until its preceding bases differ. Its maximal forward
extension would then interleave the original long repeat. -/
theorem opposite_gaps_disjoint (S : Genome α) (L : ℕ) (W : Finset (Fin L → α))
    (hf : Feasible S L W) (hL : 2 ≤ L) (hLS : L ≤ S.len)
    (t : Fin S.len) (d r : ℕ) (hrd : r < d) (hdr : d+r < S.len)
    (hrep : S.IsRepeat (L-1+r) t (advance S t d))
    (i j : ℕ) (hi : r < i) (hid : i < d) (hj : d+r < j) (hjG : j < S.len) :
    lab S L t i ≠ lab S L t j := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    intro he
    by_cases hp : S.Preceding (advance S t i) = S.Preceding (advance S t j)
    · let a := i-1
      let b := j-1
      have ha : a+1=i := by dsimp [a]; omega
      have hb : b+1=j := by dsimp [b]; omega
      have he' : edge S L t a = edge S L t b := by
        apply edge_prev_eq S L hL t a b
        · simpa only [ha,hb] using he
        · simpa only [ha,hb] using hp
      have hlabel : lab S L t a = lab S L t b := by
        rw [← lab_of_edge,← lab_of_edge,he']
      have har : r ≤ a := by omega
      have hbr : d+r ≤ b := by omega
      have hend := repeat_label_pair S L t d r r (le_refl _) hrep
      have hne := repeat_end_edge_ne S L hL t d r hrep
      have haStrict : r < a := by
        by_contra! hn
        have haeq : a=r := by omega
        have hbEq : b=d+r := by
          have hh := lab_at_most_two S L W hf hL hLS t r (d+r) b
            (by omega) hdr (by omega) hend (hend.symm.trans (haeq ▸ hlabel))
          omega
        exact hne (by simpa only [haeq,hbEq] using he')
      have hbStrict : d+r < b := by
        by_contra! hn
        have hbEq : b=d+r := by omega
        have hh := lab_at_most_two S L W hf hL hLS t r (d+r) a
          (by omega) hdr (by omega) hend (hbEq ▸ hlabel.symm)
        omega
      exact ih a (by omega) b haStrict (by omega) hbStrict (by omega) hlabel
    · have hab : advance S t i ≠ advance S t j := by
        intro h
        have := advance_offset_inj S t (by omega : i < S.len) hjG h
        omega
      obtain ⟨e,heRep,heLen⟩ := BBTEulerian.exists_maximalRepeat S.len_pos S.sym
        (a := advance S t i) (b := advance S t j) (e₀ := L-1) hab
        (by omega) (by omega) (congrFun he) hp
      have hinter : InterleavedShared S t (advance S t d)
          (advance S t i) (advance S t j) := by
        unfold InterleavedShared
        rw [distance_advance S t (by omega : i < S.len),
          distance_advance S t (by omega : d < S.len),
          distance_advance S t hjG]
        omega
      exact long_repeats_not_interleaved S L W hf ⟨L-1+r,hrep.2.1⟩ e
        t (advance S t d) (advance S t i) (advance S t j)
        hrep heRep (by change L < L-1+r+2; omega) (by omega) hinter

/-- Every overlap label in the first open gap occurs only within that
gap. The paired repeat-copy intervals exhaust the other possible
positions except for the opposite open gap. -/
theorem gap_label_closed (S : Genome α) (L : ℕ) (W : Finset (Fin L → α))
    (hf : Feasible S L W) (hL : 2 ≤ L) (hLS : L ≤ S.len)
    (t : Fin S.len) (d r : ℕ) (hrd : r < d) (hdr : d+r < S.len)
    (hrep : S.IsRepeat (L-1+r) t (advance S t d))
    (i j : ℕ) (hi : r < i) (hid : i < d) (hj : j < S.len)
    (he : lab S L t i = lab S L t j) :
    r < j ∧ j < d := by
  by_cases hjr : j ≤ r
  · have hpair := repeat_label_pair S L t d r j hjr hrep
    have hh := lab_at_most_two S L W hf hL hLS t i j (d+j)
      (by omega) hj (by omega) he hpair
    omega
  by_cases hjd : j < d
  · exact ⟨by omega,hjd⟩
  by_cases hjdr : j ≤ d+r
  · let k := j-d
    have hke : d+k=j := by dsimp [k]; omega
    have hpair := repeat_label_pair S L t d r k (by omega) hrep
    rw [hke] at hpair
    have hh := lab_at_most_two S L W hf hL hLS t i j k
      (by omega) hj (by omega) he hpair.symm
    omega
  exact False.elim (opposite_gaps_disjoint S L W hf hL hLS t d r hrd hdr hrep i j
    hi hid (by omega) hj he)

#print axioms opposite_gaps_disjoint
#print axioms gap_label_closed
#print axioms maximal_repeat_ending
#print axioms maximal_repeat_disjoint_forward

end AssemblyP1.HistoricalWindowExcursion
