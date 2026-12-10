import AssemblyP1.CleanRAMNearGuard

/-! Fixed guarded near-branch driver. The no-pairs guard is computed
from the actual input dimensions, not supplied as a successful event.
Candidate evaluation remains an explicit fixed-code contract. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearDriver
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMNearGuard CleanRAMNearPairs CleanRAMNearSource CleanRAMNearAttempt
open CleanLinearRuntime CleanNearLengthScan CleanRAMPlacement ResearchQuestions
open CleanGuardWordBounds

def code (eval : Code) : Code :=
  .seq guardCode (.branch 2 (pairsCode eval) .skip)

def GuardStable {w : ℕ} {A : Type} (P : State w → A → Prop) : Prop :=
  ∀ s u a,u.mem=s.mem → u.bits=s.bits →
    (∀ r,Untouched r → u.get r=s.get r) → P s a → P u a

theorem guarded_near_runs {n L t : ℕ} {A : Type}
    (P : State (width n L) → A → Prop) (dst : ℕ)
    (step : A → DNAGenome → A) (eval : Code) (budget c : ℕ)
    (hguard : GuardStable P) (hP : PairStable P)
    (hplace : PlacementStable P dst L)
    (limit : ℕ)
    (hL : 2≤L) (ht : t≤n+5) (hb : budget≤c*L)
    (s : State (width n L)) (a : A) (base : ℕ)
    (x : Fin (n/3) → DNARead L)
    (heval : ∀ hg : nearQ t*2≤n/3,EvalAll (L:=L) P (nearRmax L n t) dst
      (sigmaStep step) eval budget (pairList L (n/3) (nearQ t) x hg) limit)
    (hlimit : base+(n/3)*L≤ limit)
    (h13 : regVal s 13=L) (h20 : regVal s 20=n) (h21 : regVal s 21=t)
    (h22 : regVal s 22=base) (h11 : regVal s 11=dst)
    (hfit : base+(n/3)*L+L<2^width n L)
    (hdst : dst+2*L<2^width n L)
    (hsep : base+(n/3)*L ≤ dst ∨ dst+2*L ≤ base)
    (hmem : ∀ i : Fin (n/3),ReadAt s (base+i.val*L) (x i))
    (hI : P s a) :
    ∃ u k,Runs (code eval) s u k ∧
      P u ((nearList L n t x).foldl step a) ∧
      k≤(32*(67+c)+530)*n*L+45 := by
  obtain ⟨b,hbcode,hbr,hflag,hbm,hbb⟩ :=
    guard_runs s base dst hL ht h13 h20 h21 h22 h11 (by omega)
  have hbP : P b a :=
    hguard s b a hbm hbb (fun r hr=>run_frame hbcode (guard_preserves r hr)) hI
  have hbmem : ∀ i : Fin (n/3),ReadAt b (base+i.val*L) (x i) := by
    intro i j
    rw [hbm]
    exact hmem i j
  by_cases hg : nearQ t*2≤n/3
  · have hflag' : (b.get 2).val≠0 := by
      change regVal b 2≠0
      rw [hflag,ite_eq_left (by omega : 2*nearQ t≤n/3)]
      decide
    have hsize : 2*L*nearQ t≤(n/3)*L := by
      calc 2*L*nearQ t=(nearQ t*2)*L := by ring
           _ ≤ (n/3)*L := Nat.mul_le_mul_right L hg
    obtain ⟨_,_,_,_,_,h64,_,_⟩ := guards_fit n L t 0 0 0 hL ht (by omega) (by omega) (by omega)
    have hw := widen (by decide : 8≤16) h64
    obtain ⟨u,k,hu,huP,hk⟩ := near_source_runs P n t dst step eval budget c
      hP hplace limit hL (by omega) (by omega) hdst hg hb b a base x (heval hg) (by omega)
      (by omega) (by omega) hbr hbmem hbP
    exact ⟨u,1+42+(1+k),Runs.seq hbcode (Runs.yes hflag' hu),huP,by omega⟩
  · have hz : (b.get 2).val=0 := by
      change regVal b 2=0
      rw [hflag,ite_eq_right (by omega : ¬2*nearQ t≤n/3)]
    refine ⟨b,45,Runs.seq hbcode (Runs.no hz (Runs.skip b)),?_,by omega⟩
    simpa [nearList,hg] using hbP

#print axioms guarded_near_runs
end AssemblyP1.CleanRAMNearDriver
