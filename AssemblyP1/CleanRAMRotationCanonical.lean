import AssemblyP1.CleanRAMBooth
import AssemblyP1.CleanACRotation

/-! Canonical rotation equality decides the very same rotation predicate
as the existing source Aho--Corasick shortcut. The implementation can
therefore reuse the actual, proved word-RAM Booth program. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRotationCanonical
open ResearchQuestions CleanMinRotation PopulationReduction
variable {L : ℕ}

def canonical (hL : 0<L) (u : DNARead L) : List DNA :=
  rotWord u hL (boothMin u hL)

theorem shift_word (hL : 0<L) (u v : DNARead L) (k : ℕ)
    (h : ∀ i : Fin L,u ⟨(i.val+k)%L,Nat.mod_lt _ hL⟩=v i) (j : ℕ) :
    rotWord v hL j=rotWord u hL (j+k) := by
  unfold rotWord
  congr 1
  funext i
  rw [←h]
  congr 1
  apply Fin.ext
  change ((j+i.val)%L+k)%L=(j+k+i.val)%L
  rw [Nat.mod_add_mod]
  congr 1
  omega

theorem inverse_shift (hL : 0<L) (u v : DNARead L) (k : ℕ)
    (h : ∀ i : Fin L,u ⟨(i.val+k)%L,Nat.mod_lt _ hL⟩=v i) :
    ∀ i : Fin L,v ⟨(i.val+(L-k%L))%L,Nat.mod_lt _ hL⟩=u i := by
  intro i
  rw [←h]
  congr 1
  apply Fin.ext
  have hk := Nat.mod_lt k hL
  change (((i.val+(L-k%L))%L+k)%L)=i.val
  rw [Nat.mod_add_mod, ←Nat.add_mod_mod]
  have he : i.val+(L-k%L)+k%L=i.val+L := by omega
  rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

theorem canonical_iff (hL : 0<L) (u v : DNARead L) :
    canonical hL u=canonical hL v ↔ RotEquiv hL u v := by
  constructor
  · intro h
    let a := boothMin u hL
    let b := boothMin v hL
    have ha : a<L := booth_lt u hL
    have hb : b<L := booth_lt v hL
    refine ⟨a+(L-b),?_⟩
    intro i
    let j : Fin L := ⟨(i.val+(L-b))%L,Nat.mod_lt _ hL⟩
    have he := congrArg (fun xs : List DNA=>xs[j.val]!) h
    unfold canonical at he
    rw [getElem!_pos _ _ (by rw [rotWord_length]; exact j.isLt),
      getElem!_pos _ _ (by rw [rotWord_length]; exact j.isLt),
      rotWord_getElem _ _ _ _ j.isLt,rotWord_getElem _ _ _ _ j.isLt] at he
    change u ⟨(a+j.val)%L,_⟩=v ⟨(b+j.val)%L,_⟩ at he
    have h1 : (a+j.val)%L=(i.val+(a+(L-b)))%L := by
      dsimp [j]; rw [Nat.add_mod_mod]; congr 1; omega
    have h2 : (b+j.val)%L=i.val := by
      dsimp [j]; rw [Nat.add_mod_mod]
      rw [show b+(i.val+(L-b))=i.val+L by omega,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
    simpa only [h1,h2] using he
  · rintro ⟨k,hk⟩
    have h1 := shift_word hL u v k hk (boothMin v hL)
    have h2 := shift_word hL v u (L-k%L) (inverse_shift hL u v k hk) (boothMin u hL)
    unfold canonical
    apply le_antisymm
    · rw [h1,rotWord_mod u hL (boothMin v hL+k)]
      exact booth_minimal u hL _ (Nat.mod_lt _ hL)
    · rw [h2,rotWord_mod v hL (boothMin u hL+(L-k%L))]
      exact booth_minimal v hL _ (Nat.mod_lt _ hL)

#print axioms canonical_iff
end AssemblyP1.CleanRAMRotationCanonical
