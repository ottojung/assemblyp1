import AssemblyP1.CleanSuffixBatch
import AssemblyP1.CleanCircularMatcher

/-! Use only allocated states when stating substring semantics. Unused
capacity slots are not suffix-automaton states and cannot satisfy a
global uniqueness-of-representation contract. The batch threshold
algorithm is executable over the live forest. -/
namespace AssemblyP1.CleanSuffixLiveIndex
open CleanSuffixAutomaton CleanSuffixExtend CleanSuffixArrayBuild CleanSuffixLinkThreshold CleanSuffixBatch
open SourceFaithfulIs ResearchQuestions CleanCircularMatcher
variable {N : ℕ} [NeZero N]

def liveForest (b : Build N) (hb : Valid b) : LinkForest b.live where
  len v := (b.store.get (Fin.castLE hb.1.n_le v)).len
  link v := ⟨(b.store.get (Fin.castLE hb.1.n_le v)).link.val,hb.1.link_lt_n _⟩
  root := ⟨0,hb.1.n_pos⟩
  len_root := hb.1.root_len
  link_root := Fin.ext (congrArg (@Fin.val N) hb.1.root_link)
  len_link_lt v hv := by
    have hn : Fin.castLE hb.1.n_le v ≠ (0 : Fin N) := by
      intro h
      apply hv
      exact Fin.ext (congrArg (@Fin.val N) h)
    exact hb.1.link_lt _ hn

theorem live_len_bound (b : Build N) (hb : Valid b) (v : Fin b.live) :
    (liveForest b hb).len v≤ b.len := hb.1.len_le _ v.isLt

def lastAt (b : Build N) (hb : Valid b) (i : ℕ) : Fin b.live :=
  if hi : i< b.ends.size then ⟨b.ends[i].val,(hb.2.2.2 ⟨i,hi⟩).1⟩
  else (liveForest b hb).root

theorem lastAt_len (b : Build N) (hb : Valid b) (i : ℕ) (hi : i≤ b.len) :
    (liveForest b hb).len (lastAt b hb i)=i := by
  have h : i< b.ends.size := by rw [hb.2.2.1]; omega
  unfold lastAt
  rw [dite_eq_left h]
  exact (hb.2.2.2 ⟨i,h⟩).2

/-- Semantic obligation for the actual built array. Unlike the old
function-store formulation, this contract excludes unused capacity. -/
def Semantic (b : Build N) (hb : Valid b) (xs : List (Fin 4)) : Prop :=
  ∃ longest : Fin b.live → List (Fin 4),
    IsSubstringIndex (liveForest b hb) longest ∧
    ∀ i,i≤ xs.length → Rep (liveForest b hb) longest (lastAt b hb i) (xs.take i)

def labels (b : Build N) (hb : Valid b) (ell : ℕ) : Array (Fin b.live) :=
  letI : NeZero b.live := ⟨by have := hb.1.n_pos; omega⟩
  batch (liveForest b hb) b.len ell

theorem labels_correct (b : Build N) (hb : Valid b) (ell : ℕ) (v : Fin b.live) :
    letI : NeZero b.live := ⟨by have := hb.1.n_pos; omega⟩
    (labels b hb ell)[v.val]! = (liveForest b hb).threshold v ell := by
  letI : NeZero b.live := ⟨by have := hb.1.n_pos; omega⟩
  exact batch_correct _ _ _ (live_len_bound b hb) v

def positions (b : Build N) (hb : Valid b) (ell : ℕ) (G : ℕ) :
    Fin G → Fin b.live :=
  letI : NeZero b.live := ⟨by have := hb.1.n_pos; omega⟩
  let table := labels b hb ell
  fun r => table[(lastAt b hb (r.val+ell)).val]!

theorem positions_correct (b : Build N) (hb : Valid b) (ell G : ℕ) (r : Fin G) :
    positions b hb ell G r=(liveForest b hb).threshold (lastAt b hb (r.val+ell)) ell :=
  labels_correct b hb ell _

theorem circular_slice_short (D : DNAGenome) (L ell : ℕ) (he : 0< ell)
    (hL : ell≤ L) (r : Fin D.len) :
    ((circularText D L).take (r.val+ell)).drop r.val=readWord (D.window ell r) := by
  have hcap : r.val+ell≤(circularText D L).length := by
    rw [circularText_len]
    have := r.isLt
    omega
  apply List.ext_getElem
  · rw [List.length_drop,List.length_take,Nat.min_eq_left hcap,readWord_len]
    omega
  · intro i hi hj
    rw [List.getElem_drop,List.getElem_take]
    simp [circularText,readWord,List.getElem_ofFn,Genome.window]

theorem circular_ids_correct (D : DNAGenome) (L ell : ℕ) (he : 0< ell) (hL : ell≤ L)
    (b : Build N) (hb : Valid b) (hs : Semantic b hb (circularText D L))
    (r s : Fin D.len) :
    positions b hb ell D.len r=positions b hb ell D.len s ↔
      D.window ell r=D.window ell s := by
  obtain ⟨longest,hi,hlast⟩ := hs
  rw [positions_correct,positions_correct]
  have hr : r.val+ell≤(circularText D L).length := by
    rw [circularText_len]
    have := r.isLt
    omega
  have hss : s.val+ell≤(circularText D L).length := by
    rw [circularText_len]
    have := s.isLt
    omega
  rw [window_eq_iff_of_threshold_eq hi _ _ hlast (by omega : ell≤ r.val+ell)
    (by omega : ell≤ s.val+ell) hr hss]
  rw [show r.val+ell-ell=r.val by omega,show s.val+ell-ell=s.val by omega,
    circular_slice_short D L ell he hL r,circular_slice_short D L ell he hL s]
  exact (readWord_injective ell).eq_iff

#print axioms live_len_bound
#print axioms lastAt_len
#print axioms circular_ids_correct
end AssemblyP1.CleanSuffixLiveIndex
