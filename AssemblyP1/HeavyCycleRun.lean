import AssemblyP1.HeavyCycleExit
import AssemblyP1.SingleExceptionalEdge

/-! A heavy cycle occupies a single contiguous interval of circular starts.
Only uniqueness of its light exit is needed, not the incoming dual. -/
namespace AssemblyP1.HeavyCycleRun

open HeavyCycleBranching HeavyCycleExit GenomeOrbitAdapter
open OrientedRigidity SingleExceptionalEdge
open scoped Classical BigOperators
open Fin.NatCast

variable {α : Type} [Fintype α] [DecidableEq α] {G L p : ℕ}
variable [NeZero G] [NeZero p]
variable (S : ZMod G → α)
variable (C : HeavyCycle (mult (L:=L) S) p)

/-- Membership in the cycle's edge set, as a predicate on starts. -/
def inRun (z : ZMod G) : Prop := ∃ i, window (L:=L) S z=C.edge i

omit [Fintype α] in
/-- The edge immediately after a cycle edge, if outside the cycle,
is necessarily the unique exit. -/
theorem next_outside_is_exit (e : Fin L → α)
    (he : ∀ f, IsExit C f → f=e) (z : ZMod G)
    (hz : inRun S C z) (hn : ¬ inRun S C (z+1)) :
    window (L:=L) S (z+1)=e := by
  apply he
  refine ⟨window_mult_pos S _,?_,?_⟩
  · obtain ⟨i,hi⟩ := hz
    refine ⟨i+1,?_⟩
    rw [prefix_next,hi,C.head_edge]
  · intro i hi
    exact hn ⟨i,hi⟩

omit [Fintype α] in
/-- Cutting the circle at the count-one exit turns cycle membership into
a terminal interval: once a cycle edge has appeared, every subsequent
start before the exit is also on the cycle. -/
theorem terminal_interval (e : Fin L → α)
    (he : IsExit C e) (hone : mult S e=1)
    (huniq : ∀ f, IsExit C f → f=e) :
    ∃ (z : ZMod G) (a : ℕ), 0<a ∧ a<G ∧
      window (L:=L) S z=e ∧
      ∀ j : ℕ, j<G → (inRun S C (z+(j:ZMod G)) ↔ a≤j) := by
  obtain ⟨z,hz⟩ := unique_start S e hone
  let P := fun j : ℕ => inRun S C (z+(j:ZMod G))
  have hzero : ¬ P 0 := by
    rintro ⟨i,hi⟩
    have hh := (hz z).mpr rfl
    simp only [Nat.cast_zero,add_zero] at hi
    exact he.2.2 i (hh.symm.trans hi)
  have hstep : ∀ j : ℕ, j+1<G → P j → P (j+1) := by
    intro j hj hP
    by_contra hn
    have hn' : ¬ inRun S C (z+(j:ZMod G)+1) := by
      simpa [P,Nat.cast_add,add_assoc] using hn
    have hnext := next_outside_is_exit S C e huniq (z+(j:ZMod G)) hP hn'
    have hbad := (hz _).mp hnext
    have hmod : ((j+1:ℕ):ZMod G)=0 := by
      apply add_left_cancel (a:=z)
      simpa [Nat.cast_add,add_assoc] using hbad
    have hh := congrArg ZMod.val hmod
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hj,ZMod.val_zero] at hh
    omega
  have hex : ∃ j : ℕ, j<G ∧ P j := by
    have hp : 0 < mult S (C.edge 0) := by have := C.heavy 0; omega
    unfold mult at hp
    obtain ⟨t,ht⟩ := Finset.card_pos.mp hp
    have hw := (Finset.mem_filter.mp ht).2
    let j := t-z
    refine ⟨j.val,j.val_lt,⟨0,?_⟩⟩
    rw [ZMod.natCast_zmod_val]
    have h : z+j=t := by dsimp [j]; abel
    rwa [h]
  let a := Nat.find hex
  have ha := Nat.find_spec hex
  have hapos : 0<a := by
    by_contra! hh
    have h0 : a=0 := by omega
    exact hzero (h0 ▸ ha.2)
  refine ⟨z,a,hapos,ha.1,(hz z).mpr rfl,?_⟩
  intro j hj
  constructor
  · intro h
    exact Nat.find_min' hex ⟨hj,h⟩
  · intro h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    induction k with
    | zero => simpa using ha.2
    | succ k ih =>
      exact hstep (a+k) (by omega) (ih (by omega) (by omega))

#print axioms terminal_interval


omit [Fintype α] in
/-- Cycle edges are distinct because their tails are distinct. -/
theorem edge_injective : Function.Injective C.edge := by
  intro i j hij
  apply C.vert_inj
  rw [← C.tail_edge i, ← C.tail_edge j, hij]

omit [Fintype α] in
/-- Count all starts on the cycle by adding its edge multiplicities. -/
theorem card_run :
    (Finset.univ.filter (inRun S C)).card=∑ i, mult S (C.edge i) := by
  classical
  let F := fun i : Fin p => (Finset.univ : Finset (ZMod G)).filter
    (fun z => window (L:=L) S z=C.edge i)
  have hdisj : (↑(Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint F := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    apply hij
    exact edge_injective S C ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  have heq : Finset.univ.filter (inRun S C) = Finset.univ.biUnion F := by
    ext z
    simp [inRun,F]
  rw [heq,Finset.card_biUnion hdisj]
  rfl

omit [Fintype α] in
theorem terminal_interval_card (z : ZMod G) (a : ℕ)
    (h : ∀ j : ℕ, j<G → (inRun S C (z+(j:ZMod G)) ↔ a≤j)) :
    (Finset.univ.filter (inRun S C)).card=G-a := by
  classical
  rw [← Nat.card_Ico a G]
  apply Finset.card_bij (fun t _ => (t-z).val)
  · intro t ht
    have hp := (Finset.mem_filter.mp ht).2
    have hval : z+(((t-z).val:ℕ):ZMod G)=t := by rw [ZMod.natCast_zmod_val]; abel
    exact Finset.mem_Ico.mpr ⟨(h _ (t-z).val_lt).mp (hval.symm ▸ hp),(t-z).val_lt⟩
  · intro t ht u hu he
    have hh := congrArg (fun n : ℕ => (n:ZMod G)) he
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hh
    exact sub_left_inj.mp hh
  · intro j hj
    obtain ⟨ha,hG⟩ := Finset.mem_Ico.mp hj
    refine ⟨z+(j:ZMod G),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h j hG).mpr ha⟩,?_⟩
    rw [show z+(j:ZMod G)-z=(j:ZMod G) by abel,ZMod.val_natCast,Nat.mod_eq_of_lt hG]

omit [Fintype α] in
/-- The run length is exactly the sum of all cycle multiplicities,
and in particular at least two full laps. -/
theorem terminal_interval_length (z : ZMod G) (a : ℕ)
    (h : ∀ j : ℕ, j<G → (inRun S C (z+(j:ZMod G)) ↔ a≤j)) :
    G-a=∑ i, mult S (C.edge i) ∧ 2*p≤G-a := by
  have he := (terminal_interval_card S C z a h).symm.trans (card_run S C)
  refine ⟨he,?_⟩
  rw [he]
  have hh := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin p)))
    (fun i _ => C.heavy i)
  simpa [Nat.mul_comm] using hh

omit [Fintype α] in
/-- Adjacent cycle windows have successive cycle indices. -/
theorem next_cycle_index (z : ZMod G) (i j : Fin p)
    (hi : window (L:=L) S z=C.edge i)
    (hj : window (L:=L) S (z+1)=C.edge j) : j=i+1 := by
  apply C.vert_inj
  rw [← C.tail_edge j,← hj,prefix_next,hi,C.head_edge]

omit [Fintype α] in
/-- From the first cycle window the whole run follows a periodic
sequence of edge types, with period p. -/
theorem run_windows (z : ZMod G) (a : ℕ) (ha : a<G)
    (h : ∀ j : ℕ, j<G → (inRun S C (z+(j:ZMod G)) ↔ a≤j)) :
    ∃ i : Fin p, ∀ j : ℕ, j<G-a →
      window (L:=L) S (z+((a+j:ℕ):ZMod G))=C.edge (i+(j:Fin p)) := by
  obtain ⟨i,hi⟩ := (h a ha).mpr le_rfl
  refine ⟨i,?_⟩
  intro j
  induction j with
  | zero => intro _; simpa using hi
  | succ j ih =>
    intro hj
    have hlt : a+(j+1)<G := by omega
    obtain ⟨k,hk⟩ := (h _ hlt).mpr (by omega)
    have hk' : window (L:=L) S ((z+((a+j:ℕ):ZMod G))+1)=C.edge k := by
      simpa [Nat.cast_add,add_assoc] using hk
    have hind := next_cycle_index S C _ _ _ (ih (by omega)) hk'
    rw [hk,hind]
    congr 1
    push_cast
    abel

#print axioms terminal_interval_length
#print axioms run_windows


omit [Fintype α] in
/-- A cycle's windows spell one periodic letter sequence. -/
theorem cycle_letter (hL : 0<L) (i : Fin p) (d : ℕ) (hd : d<L) :
    C.edge i ⟨d,hd⟩=C.edge (i+(d:Fin p)) ⟨0,hL⟩ := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    have hd' : d<L-1 := by omega
    have he : winSuffix (C.edge i)=winPrefix (C.edge (i+1)) :=
      (C.head_edge i).trans (C.tail_edge (i+1)).symm
    have h := congrFun he (⟨d,hd'⟩ : Fin (L-1))
    change C.edge i ⟨d+1,hd⟩=C.edge (i+1) ⟨d,by omega⟩ at h
    rw [h,ih (i+1) (by omega)]
    congr 1
    push_cast
    abel

omit [Fintype α] in
/-- The whole overlapping letter interval is periodic, including the
last L-1 letters beyond the last start. -/
theorem run_letters (hL : 0<L) (z : ZMod G) (a : ℕ) (ha : a<G)
    (h : ∀ j : ℕ, j<G → (inRun S C (z+(j:ZMod G)) ↔ a≤j)) :
    ∃ i : Fin p, ∀ k : ℕ, k<G-a+L-1 →
      S (z+((a+k:ℕ):ZMod G))=C.edge (i+(k:Fin p)) ⟨0,hL⟩ := by
  obtain ⟨i,hi⟩ := run_windows S C z a ha h
  refine ⟨i,?_⟩
  intro k hk
  let j := min k (G-a-1)
  let d := k-j
  have hj : j<G-a := by dsimp [j]; omega
  have hjk : j≤k := min_le_left _ _
  have hd : d<L := by dsimp [d,j]; omega
  have hsum : j+d=k := by dsimp [d]; omega
  have hw := congrFun (hi j hj) (⟨d,hd⟩ : Fin L)
  change S (z+((a+j:ℕ):ZMod G)+(d:ZMod G))=C.edge (i+(j:Fin p)) ⟨d,hd⟩ at hw
  rw [cycle_letter S C hL] at hw
  have h1 : z+((a+j:ℕ):ZMod G)+(d:ZMod G)=z+((a+k:ℕ):ZMod G) := by
    rw [← hsum]
    push_cast
    abel
  have h2 : i+(j:Fin p)+(d:Fin p)=i+(k:Fin p) := by
    rw [← hsum]
    push_cast
    abel
  rwa [h1,h2] at hw

omit [Fintype α] in
/-- Periodicity written directly as a letter equality between starts
separated by one full cycle period. -/
theorem run_periodic (hL : 0<L) (z : ZMod G) (a : ℕ) (ha : a<G)
    (h : ∀ j : ℕ, j<G → (inRun S C (z+(j:ZMod G)) ↔ a≤j))
    (k : ℕ) (hk : k+p<G-a+L-1) :
    S (z+((a+k:ℕ):ZMod G))=S (z+((a+k+p:ℕ):ZMod G)) := by
  obtain ⟨i,hi⟩ := run_letters S C hL z a ha h
  rw [show a+k+p=a+(k+p) by omega,hi k (by omega),hi (k+p) hk]
  congr 1
  push_cast
  have hp : (p:Fin p)=0 := by
    apply Fin.ext
    simp
  rw [hp,add_zero]

#print axioms run_letters
#print axioms run_periodic


section Genome

open GenomeSpectrumFibre SourceFaithfulIs ResearchQuestions ExactReadLikelihood

/-- Transfer cycle data to the additive circular-index model without
changing its edges or vertices. -/
def zCycle (T : DNAGenome) (L : ℕ) [NeZero T.len]
    (C : HeavyCycle (readCount T L) p) :
    HeavyCycle (mult (L:=L) (zWord T.sym)) p where
  vert := C.vert
  edge := C.edge
  vert_inj := C.vert_inj
  tail_edge := C.tail_edge
  head_edge := C.head_edge
  heavy := by
    intro i
    rw [mult_zWord,← readCount_eq_spec]
    exact C.heavy i

/-- The complete single-run certificate on the actual promise class.
The cut start is a count-one exit, and all cycle starts form one
terminal interval, with exactly the indicated periodic letters. -/
theorem genome_single_run (T : DNAGenome) (L : ℕ)
    (hL : 2≤L) (hp : T.IsPrimitive) (hf : spectrumFibreCard T L=1)
    [NeZero T.len] (C : HeavyCycle (readCount T L) p) :
    ∃ (z : ZMod T.len) (a : ℕ) (e : DNARead L) (i : Fin p),
      0<a ∧ a<T.len ∧ IsExit C e ∧ readCount T L e=1 ∧
      window (L:=L) (zWord T.sym) z=e ∧
      T.len-a=∑ j, readCount T L (C.edge j) ∧ 2*p≤T.len-a ∧
      (∀ j : ℕ, j<T.len →
        ((∃ k, window (L:=L) (zWord T.sym) (z+(j:ZMod T.len))=C.edge k) ↔ a≤j)) ∧
      (∀ k : ℕ, k<T.len-a+L-1 →
        zWord T.sym (z+((a+k:ℕ):ZMod T.len))=
          C.edge (i+(k:Fin p)) ⟨0,by omega⟩) := by
  let U := zWord T.sym
  let V := zCycle T L C
  have hm : mult (L:=L) U = readCount T L := by
    rw [mult_zWord,← readCount_eq_spec]
  obtain ⟨e,he,hc,hu⟩ := genome_unique_exit T L hL hp hf C
  have he' : IsExit V e := by
    refine ⟨?_,he.2.1,he.2.2⟩
    rw [hm,hc]
    norm_num
  have hu' : ∀ f, IsExit V f → f=e := by
    intro f hf'
    apply hu
    refine ⟨?_,hf'.2.1,hf'.2.2⟩
    have hh := hf'.1
    rwa [hm] at hh
  obtain ⟨z,a,ha,hlt,hz,hinterval⟩ :=
    terminal_interval U V e he' (by rw [hm,hc]) hu'
  obtain ⟨hcount,htwo⟩ := terminal_interval_length U V z a hinterval
  obtain ⟨i,hi⟩ := run_letters U V (by omega) z a hlt hinterval
  change T.len-a=∑ i, mult U (C.edge i) at hcount
  rw [hm] at hcount
  exact ⟨z,a,e,i,ha,hlt,he,hc,hz,hcount,htwo,hinterval,hi⟩

#print axioms genome_single_run
end Genome

end AssemblyP1.HeavyCycleRun
