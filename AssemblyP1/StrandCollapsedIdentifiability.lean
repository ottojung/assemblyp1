import AssemblyP1.DNAMolecules
import AssemblyP1.ResearchPopulation

/-!
# Strand-collapsed read-law ambiguity

The observation is a uniformly sampled start, followed by the canonical
reverse-complement class map. This is a probability experiment, independent
of the physical-flow candidate restrictions.
-/
namespace AssemblyP1.StrandCollapsedIdentifiability
open SourceFaithfulIs ResearchQuestions ResearchPopulation DNAMolecules
open Finset FiniteReadRecovery
open scoped Classical BigOperators

/-- A genome read in the opposite orientation. -/
def reverseGenome (S : DNAGenome) : DNAGenome :=
  ⟨S.len,S.len_pos,reverseComplement S.sym⟩

/-- The uniform-start law on canonical reverse-complement representatives.
Noncanonical words have probability zero. -/
noncomputable def moleculeReadLaw (S : DNAGenome) (L : ℕ) : DNARead L → ℝ :=
  fun w => ∑ t : Fin S.len, if representative (S.window L t) = w then
    1/(S.len:ℝ) else 0

/-- Strand collapse preserves total mass; this is an actual read law. -/
theorem moleculeReadLaw_isPmf (S : DNAGenome) (L : ℕ) :
    IsPmf (moleculeReadLaw S L) := by
  classical
  constructor
  · intro w
    unfold moleculeReadLaw
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> positivity
  · unfold moleculeReadLaw
    rw [Finset.sum_comm]
    have he : (∑ i : Fin S.len, ∑ w : DNARead L,
        if representative (S.window L i) = w then 1/(S.len:ℝ) else 0) =
        ∑ _i : Fin S.len, 1/(S.len:ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp
    rw [he]
    have hp : (S.len:ℝ) ≠ 0 := by exact_mod_cast S.len_pos.ne'
    simp [Finset.sum_const,nsmul_eq_mul,hp]

/-- Equality up to either rotation or reverse-complement rotation. -/
def IsDihedralEquivalent (D S : DNAGenome) : Prop :=
  IsRotation D S ∨ IsRotation D (reverseGenome S)

namespace Family

/-- A run of L As, one marker (C or G), and L-1 Ts. -/
def circle (L : ℕ) (hL : 2 ≤ L) (marker : DNA) : DNAGenome :=
  ⟨2*L, by omega, fun i => if i.val < L then 0 else if i.val = L then marker else 3⟩

private theorem marker_unique (L : ℕ) (hL : 2 ≤ L) (m : DNA)
    (hmA : m ≠ 0) (hmT : m ≠ 3) (i : Fin (2*L)) :
    (circle L hL m).sym i = m ↔ i.val = L := by
  change (if i.val < L then (0:DNA) else if i.val = L then m else 3) = m ↔ _
  split_ifs <;> simp_all [Ne.symm hmA, Ne.symm hmT]; omega

private theorem cycl_eq (L : ℕ) (hL : 2 ≤ L) (m : DNA) (i : ℕ) :
    (circle L hL m).cycl i =
      if i % (2*L) < L then 0 else if i % (2*L) = L then m else 3 := rfl

private theorem primitive (L : ℕ) (hL : 2 ≤ L) (m : DNA)
    (hmA : m ≠ 0) (hmT : m ≠ 3) :
    PopulationReduction.IsPrimitive (circle L hL m).sym := by
  rintro ⟨H,hH,U,q,hq,hprod,h⟩
  change H*q = 2*L at hprod
  have h2 : 2*H ≤ H*q := by nlinarith
  have hHL : H ≤ L := by omega
  let i : Fin (2*L) := ⟨L,by omega⟩
  let j : Fin (2*L) := ⟨L%H,by have := Nat.mod_lt L hH; omega⟩
  have hsame : (circle L hL m).sym i = (circle L hL m).sym j := by
    rw [h i,h j]
    congr 1
    apply Fin.ext
    change L%H = (L%H)%H
    rw [Nat.mod_mod]
  have hi : (circle L hL m).sym i = m := (marker_unique L hL m hmA hmT i).2 rfl
  have hj := (marker_unique L hL m hmA hmT j).1 (hsame.symm.trans hi)
  change L%H = L at hj
  have := Nat.mod_lt L hH
  omega

private theorem long_agree_ordered (L : ℕ) (hL : 2 ≤ L) (m : DNA)
    (hmA : m ≠ 0) (hmT : m ≠ 3)
    (e : ℕ) (he : L-1 ≤ e) (a b : Fin (2*L))
    (hab : a.val < b.val) (hag : (circle L hL m).Agree e a b) :
    a.val = 0 ∧ b.val = 1 := by
  have hfirst := hag ⟨0,by omega⟩
  change (circle L hL m).cycl (a.val+0) = (circle L hL m).cycl (b.val+0) at hfirst
  rw [cycl_eq,cycl_eq,Nat.add_zero,Nat.add_zero,Nat.mod_eq_of_lt a.isLt,
    Nat.mod_eq_of_lt b.isLt] at hfirst
  by_cases hb : b.val < L
  · have ha : a.val < L := by omega
    by_cases hb1 : b.val ≤ 1
    · omega
    · let d : Fin e := ⟨L-b.val,by omega⟩
      have hd := hag d
      change (circle L hL m).cycl (a.val + (L-b.val)) =
        (circle L hL m).cycl (b.val + (L-b.val)) at hd
      rw [cycl_eq,cycl_eq,Nat.mod_eq_of_lt (by omega : a.val+(L-b.val)<2*L),
        Nat.mod_eq_of_lt (by omega : b.val+(L-b.val)<2*L)] at hd
      have hx : a.val+(L-b.val)<L := by omega
      have hy : b.val+(L-b.val)=L := by omega
      rw [hy,ite_eq_left hx,ite_eq_right (by omega : ¬ L < L),ite_eq_left rfl] at hd
      exact (hmA hd.symm).elim
  · by_cases hbL : b.val = L
    · have ha : a.val < L := by omega
      rw [ite_eq_left ha,ite_eq_right hb,ite_eq_left hbL] at hfirst
      exact (hmA hfirst.symm).elim
    · have hbT : L < b.val := by omega
      have haT : L < a.val := by
        by_contra! h
        by_cases ha : a.val < L
        · rw [ite_eq_left ha,ite_eq_right hb,ite_eq_right hbL] at hfirst
          exact (by decide : (0:DNA) ≠ 3) hfirst
        · have haL : a.val = L := by omega
          rw [ite_eq_right ha,ite_eq_left haL,ite_eq_right hb,ite_eq_right hbL] at hfirst
          exact hmT hfirst
      let d : Fin e := ⟨2*L-b.val,by omega⟩
      have hd := hag d
      change (circle L hL m).cycl (a.val+(2*L-b.val)) =
        (circle L hL m).cycl (b.val+(2*L-b.val)) at hd
      rw [cycl_eq,cycl_eq,Nat.mod_eq_of_lt (by omega : a.val+(2*L-b.val)<2*L)] at hd
      have hy : b.val+(2*L-b.val)=2*L := by omega
      rw [hy,Nat.mod_self,ite_eq_right (by omega : ¬ a.val+(2*L-b.val)<L),
        ite_eq_right (by omega : a.val+(2*L-b.val)≠L),ite_eq_left (by omega : 0<L)] at hd
      exact ((by decide : (3:DNA) ≠ 0) hd).elim

private theorem long_agree (L : ℕ) (hL : 2 ≤ L) (m : DNA)
    (hmA : m ≠ 0) (hmT : m ≠ 3)
    (e : ℕ) (he : L-1 ≤ e) (a b : Fin (2*L)) (hne : a ≠ b)
    (hag : (circle L hL m).Agree e a b) :
    (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) := by
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact Or.inl (long_agree_ordered L hL m hmA hmT e he a b h hag)
  · have hh := long_agree_ordered L hL m hmA hmT e he b a h
        (fun d => (hag d).symm)
    exact Or.inr ⟨hh.2,hh.1⟩

private theorem p2 (L : ℕ) (hL : 2 ≤ L) (m : DNA)
    (hmA : m ≠ 0) (hmT : m ≠ 3) :
    P2 (circle L hL m).len_pos L (circle L hL m).sym := by
  constructor
  · intro e a b c h
    change (circle L hL m).IsTripleRepeat e.val a b c at h
    by_contra! he
    obtain ⟨_,_,hab,hac,hbc,habw,hacw,_,_,_⟩ := h
    have h1 := long_agree L hL m hmA hmT e.val he a b hab habw
    have h2 := long_agree L hL m hmA hmT e.val he a c hac hacw
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    all_goals apply hbc; apply Fin.ext; omega
  · intro e f a b c d hab hcd hi
    change (circle L hL m).IsRepeat e.val a b at hab
    change (circle L hL m).IsRepeat f.val c d at hcd
    change Interleaved (circle L hL m) a b c d at hi
    by_contra! he
    have h1 := long_agree L hL m hmA hmT e.val (by omega) a b hab.2.2.1 hab.2.2.2.1
    have h2 := long_agree L hL m hmA hmT f.val (by omega) c d hcd.2.2.1 hcd.2.2.2.1
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · exact hi.1.2.1 (Fin.ext (by omega))
    · exact hi.1.2.2.1 (Fin.ext (by omega))
    · exact hi.1.2.2.1 (Fin.ext (by omega))
    · exact hi.1.2.1 (Fin.ext (by omega))

theorem primitiveP2 (L : ℕ) (hL : 2 ≤ L) (m : DNA)
    (hmA : m ≠ 0) (hmT : m ≠ 3) : PrimitiveP2 (circle L hL m) L :=
  ⟨primitive L hL m hmA hmT,p2 L hL m hmA hmT⟩

private def reflectedStart (L : ℕ) (i : Fin (2*L)) : Fin (2*L) :=
  if h : 1 ≤ i.val ∧ i.val ≤ L then ⟨L+1-i.val,by omega⟩ else i

private theorem reflect_involution (L : ℕ) :
    Function.Involutive (reflectedStart L) := by
  intro i
  unfold reflectedStart
  split
  · rename_i h
    have hh : 1 ≤ L+1-i.val ∧ L+1-i.val ≤ L := by omega
    simp only [dite_eq_left hh]
    apply Fin.ext
    change L+1-(L+1-i.val) = i.val
    omega
  · rename_i h
    simp

private def startPermutation (L : ℕ) : Fin (2*L) ≃ Fin (2*L) :=
  ⟨reflectedStart L,reflectedStart L,reflect_involution L,reflect_involution L⟩

private theorem representative_window_eq (L : ℕ) (hL : 2 ≤ L)
    (i : Fin (2*L)) :
    representative ((circle L hL 1).window L i) =
      representative ((circle L hL 2).window L (reflectedStart L i)) := by
  by_cases hi : 1 ≤ i.val ∧ i.val ≤ L
  · apply (representative_eq_iff _ _).2
    right
    funext j
    have hrev : j.rev.val = L-(j.val+1) := Fin.val_rev j
    unfold reverseComplement
    change (circle L hL 1).cycl (i.val+j.val) =
      complement ((circle L hL 2).cycl ((reflectedStart L i).val+j.rev.val))
    have hri : (reflectedStart L i).val = L+1-i.val := by
      simp [reflectedStart,hi]
    rw [cycl_eq,cycl_eq,hri,hrev,
      Nat.mod_eq_of_lt (by omega : i.val+j.val < 2*L),
      Nat.mod_eq_of_lt (by omega : L+1-i.val+(L-(j.val+1)) < 2*L)]
    by_cases hp : i.val+j.val<L
    · rw [ite_eq_left hp,ite_eq_right (by omega : ¬ L+1-i.val+(L-(j.val+1))<L),
        ite_eq_right (by omega : L+1-i.val+(L-(j.val+1))≠L)]
      decide
    · by_cases he : i.val+j.val=L
      · rw [ite_eq_right hp,ite_eq_left he,
          ite_eq_right (by omega : ¬ L+1-i.val+(L-(j.val+1))<L),
          ite_eq_left (by omega : L+1-i.val+(L-(j.val+1))=L)]
        decide
      · rw [ite_eq_right hp,ite_eq_right he,
          ite_eq_left (by omega : L+1-i.val+(L-(j.val+1))<L)]
        decide
  · apply (representative_eq_iff _ _).2
    left
    funext j
    have hr : reflectedStart L i=i := by simp [reflectedStart,hi]
    rw [hr]
    change (circle L hL 1).cycl (i.val+j.val) =
      (circle L hL 2).cycl (i.val+j.val)
    rw [cycl_eq,cycl_eq]
    have hn : (i.val+j.val) % (2*L) ≠ L := by
      by_cases hlt : i.val+j.val < 2*L
      · rw [Nat.mod_eq_of_lt hlt]
        omega
      · rw [Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega : i.val+j.val-2*L < 2*L)]
        omega
    simp [hn]

theorem equal_molecule_laws (L : ℕ) (hL : 2 ≤ L) :
    moleculeReadLaw (circle L hL 1) L = moleculeReadLaw (circle L hL 2) L := by
  funext w
  unfold moleculeReadLaw
  change (∑ i : Fin (2*L), if representative ((circle L hL 1).window L i)=w then
      1/((2*L:ℕ):ℝ) else 0) =
    ∑ i : Fin (2*L), if representative ((circle L hL 2).window L i)=w then
      1/((2*L:ℕ):ℝ) else 0
  apply Finset.sum_equiv (startPermutation L) (fun _ => by simp)
  intro i _
  change (if representative ((circle L hL 1).window L i)=w then
      1/((2*L:ℕ):ℝ) else 0) =
    (if representative ((circle L hL 2).window L (reflectedStart L i))=w then
      1/((2*L:ℕ):ℝ) else 0)
  rw [representative_window_eq L hL i]

private theorem not_rotation (L : ℕ) (hL : 2 ≤ L) :
    ¬ IsRotation (circle L hL 2) (circle L hL 1) := by
  rintro ⟨hlen,k,h⟩
  let i : Fin (circle L hL 1).len := ⟨L,by change L < 2*L; omega⟩
  have hh := h i
  change (circle L hL 2).cycl (L+k) = (circle L hL 1).sym i at hh
  have hm : (circle L hL 1).sym i = 1 :=
    (marker_unique L hL 1 (by decide) (by decide) i).2 rfl
  have hn := hh.trans hm
  rw [cycl_eq] at hn
  split_ifs at hn <;> contradiction

private theorem not_reverse_rotation (L : ℕ) (hL : 2 ≤ L) :
    ¬ IsRotation (circle L hL 2) (reverseGenome (circle L hL 1)) := by
  rintro ⟨hlen,k,h⟩
  let i : Fin (2*L) := ⟨L-1,by omega⟩
  have hi := h i
  change (circle L hL 2).cycl (L-1+k) = complement ((circle L hL 1).sym i.rev) at hi
  have hr : i.rev.val = L := by rw [Fin.val_rev]; dsimp [i]; omega
  have hm := (marker_unique L hL 1 (by decide) (by decide) i.rev).2 hr
  rw [hm] at hi
  have h2 : complement (1:DNA)=2 := by decide
  rw [h2] at hi
  have hs := (marker_unique L hL 2 (by decide) (by decide)
    ⟨(L-1+k)%(2*L),Nat.mod_lt _ (by omega)⟩).1 hi
  change (L-1+k)%(2*L)=L at hs
  rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : L-1<2*L)] at hs
  have hb := Nat.mod_lt k (by omega : 0<2*L)
  have hk : k%(2*L)=1 := by
    by_cases ht : L-1+k%(2*L)<2*L
    · rw [Nat.mod_eq_of_lt ht] at hs
      omega
    · rw [Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega : L-1+k%(2*L)-2*L<2*L)] at hs
      omega
  let j : Fin (2*L) := ⟨2*L-1,by omega⟩
  have hj := h j
  change (circle L hL 2).cycl (2*L-1+k) =
    complement ((circle L hL 1).sym j.rev) at hj
  have hz : j.rev.val = 0 := by rw [Fin.val_rev]; dsimp [j]; omega
  have ha : (circle L hL 1).sym j.rev = 0 := by
    change (if j.rev.val < L then (0:DNA) else if j.rev.val = L then 1 else 3)=0
    rw [ite_eq_left (by omega)]
  rw [ha,cycl_eq,Nat.add_mod,Nat.mod_eq_of_lt (by omega : 2*L-1<2*L),hk] at hj
  have hadd : 2*L-1+1=2*L := by omega
  rw [hadd,Nat.mod_self,ite_eq_left (by omega : 0<L)] at hj
  exact (by decide : (0:DNA) ≠ complement 0) hj

theorem not_dihedral (L : ℕ) (hL : 2 ≤ L) :
    ¬ IsDihedralEquivalent (circle L hL 2) (circle L hL 1) := by
  rintro (h|h)
  · exact not_rotation L hL h
  · exact not_reverse_rotation L hL h

end Family
/-- At every read length at least two, strand-collapsing destroys the
oriented primitive-P2 identifiability guarantee, even up to dihedral equivalence. -/
theorem ambiguity (L : ℕ) (hL : 2 ≤ L) :
    ∃ S D : DNAGenome, S.len = 2*L ∧ D.len = S.len ∧
      PrimitiveP2 S L ∧ PrimitiveP2 D L ∧
      ¬ IsDihedralEquivalent D S ∧ moleculeReadLaw S L = moleculeReadLaw D L :=
  ⟨Family.circle L hL 1,Family.circle L hL 2,rfl,rfl,
    Family.primitiveP2 L hL 1 (by decide) (by decide),
    Family.primitiveP2 L hL 2 (by decide) (by decide),
    Family.not_dihedral L hL,Family.equal_molecule_laws L hL⟩

#print axioms ambiguity
end AssemblyP1.StrandCollapsedIdentifiability
