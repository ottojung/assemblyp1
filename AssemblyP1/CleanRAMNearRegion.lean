import Mathlib.Data.Nat.Basic

/-! Address arithmetic for the actual prepared near-evaluator region.
The candidate buffer has 2L cells; its persistent winner has another
2L; representative pairs have 4L; score pairs have 12L (of which at
most 10L are used). The final 64 cells reserve the score's two spills,
seven descriptor cells, and the surrounding controller's spills.
All sizes are derived from the candidate and index bounds, not from
the unknown true genome length. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearRegion

def winnerBase (base L : ℕ) : ℕ := base+2*L
def repsBase (base L : ℕ) : ℕ := base+4*L
def pairsBase (base L : ℕ) : ℕ := base+8*L
def spillBase (base L : ℕ) : ℕ := base+20*L
def endAddr (base L : ℕ) : ℕ := spillBase base L+64

/-- Every actual occupied cell and one-past-end address fits. The
extra representative read at ptr+1 also fits on an empty list. -/
theorem addresses (base L h R E limit : ℕ)
    (hh : h≤2*L) (hR : R≤2*L) (hE : E≤5*L)
    (hf : endAddr base L<limit) :
    base+h<limit ∧ winnerBase base L+2*L<limit ∧
    repsBase base L+2*R+1<limit ∧ pairsBase base L+2*E<limit ∧
    spillBase base L+9<limit := by
  simp only [endAddr,spillBase] at hf
  simp only [winnerBase,repsBase,pairsBase,spillBase]
  omega

/-- The source, persistent winner, representative pairs, scoring pairs,
score spill/descriptor and controller spill regions do not overlap.
The regions are half-open and may be exactly adjacent. -/
theorem disjoint (base L h R E : ℕ)
    (hh : h≤2*L) (hR : R≤2*L) (hE : E≤5*L) :
    base+h≤winnerBase base L ∧
    winnerBase base L+2*L≤repsBase base L ∧
    repsBase base L+2*R≤pairsBase base L ∧
    pairsBase base L+2*E≤spillBase base L ∧
    spillBase base L+2+7≤spillBase base L+9 ∧
    spillBase base L+9+11≤endAddr base L := by
  simp only [winnerBase,repsBase,pairsBase,spillBase,endAddr]
  omega

theorem log_addresses (base L logBase cap j limit : ℕ)
    (hbase : endAddr base L<limit)
    (hlogs : logBase+max 2 cap+1≤base) (hj : j≤max 2 cap) :
    logBase+j<limit ∧ logBase+j<spillBase base L := by
  simp only [endAddr,spillBase] at hbase ⊢
  omega

/-- The instruction bound for the already prepared evaluator is
uniform in the read length, including zero representative pairs,
invalid scores and replacement of the persistent winner. -/
theorem prepared_cost (L h R E k : ℕ)
    (hL : 2≤L) (hh : h≤2*L) (hR : R≤2*L) (hE : E≤5*L)
    (hk : k≤68*R+24*E+12*h+240) :
    k≤400*L := by omega

#print axioms addresses
#print axioms disjoint
#print axioms log_addresses
#print axioms prepared_cost
end AssemblyP1.CleanRAMNearRegion
