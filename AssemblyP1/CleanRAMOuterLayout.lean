import AssemblyP1.CleanRAMMatcherShifted
import AssemblyP1.CleanRAMGraphPayloadRows
import AssemblyP1.CleanRAMPreparedLarge
import AssemblyP1.CleanRAMEulerHandoff
import AssemblyP1.CleanRAMNearCandidateData

/-! One linear address plan derived only from the input dimensions.
The low controller header, shifted input, matcher, shared table, graph,
large vectors/Euler workspace and near workspace are disjoint. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMOuterLayout
open CleanRAMArithmetic CleanRAMLargePersistent CleanRAMLargeVectorInit
open CleanRAMEulerHandoff CleanRAMNearCandidateInit CleanRAMNearIndexLayout
open CleanRAMMatcherShifted CleanRAMNearCandidateData

def descriptor (n L : ℕ) := 64*(n*L)+128
def graphBase (n L : ℕ) := descriptor n L+n+L+64
def nearBase (n L : ℕ) := 192*(n*L)+512
def limit (n L : ℕ) := nearBase n L+166*L+96
def graphBound (n L dn : ℕ) :=
  graphBase n L+9*dn+8+16*(L-1)*dn+7*dn+10*(2*dn+1)+18*dn+2

theorem limit_fit (n L : ℕ) (hL : 2≤L) (hn : 64*L≤n) :
    limit n L<2^width n L := by
  have hf := filter_bound_fit n L hL
  have hm := Nat.mul_le_mul_left n hn
  have h1 := Nat.mul_le_mul_left L (show 128≤n by omega)
  have h2 := Nat.mul_le_mul_left n (show 2≤L by omega)
  unfold limit nearBase
  apply lt_of_le_of_lt _ hf
  nlinarith

theorem matcher_before (n L alloc : ℕ) (hL : 2≤L) (hn : 64*L≤n)
    (ha : alloc≤n*L+33+8+8*(n*L)) :
    alloc+16*CleanRAMMatcherShifted.capacity n L≤descriptor n L := by
  have hm := Nat.mul_le_mul_left n hL
  unfold CleanRAMMatcherShifted.capacity descriptor
  nlinarith

theorem graph_before (n L dn : ℕ) (hL : 2≤L) (hn : 64*L≤n)
    (hd : dn≤n) :
    graphBound n L dn≤header (nearBase n L) := by
  have hm := Nat.mul_le_mul_left (L-1) hd
  have he : L-1+1=L := by omega
  have hp : (L-1)*n+n=n*L := by
    calc
      (L-1)*n+n = (L-1+1)*n := by ring
      _ = n*L := by rw [he,Nat.mul_comm]
  have h2 := Nat.mul_le_mul_left n hL
  have hmul16 : 16*(L-1)*dn≤16*(n*L) := by
    rw [Nat.mul_assoc]
    omega
  unfold graphBound graphBase descriptor header nearBase
  omega

set_option maxHeartbeats 1500000 in
theorem layout (n L K cap dn E C out : ℕ) (hL : 2≤L) (hn : 64*L≤n)
    (hd : dn≤n) (hE : E≤dn) (hK : K≤2*E) (hC : C≤dn)
    (hc : cap≤n+L)
    (hout : graphBase n L≤out)
    (hout' : out≤graphBase n L+9*dn+8+16*(L-1)*dn) :
    let p := out+7*E+10*(K+1)+K+3*E
    Layout n L K cap 32 (32+n*L) (descriptor n L) out p C E ∧
      out+7*E+5*(K+1)≤p ∧
      endAddr p C E+K≤header (nearBase n L) ∧
      (∀ h≤n,outputBase p C E h+h≤header (nearBase n L)) ∧
      workEnd (nearBase n L) L<2^width n L := by
  dsimp only
  have hfit := limit_fit n L hL hn
  have hg := graph_before n L dn hL hn hd
  have hm := Nat.mul_le_mul_left (L-1) hd
  have he : L-1+1=L := by omega
  have hp : (L-1)*n+n=n*L := by
    calc
      (L-1)*n+n = (L-1+1)*n := by ring
      _ = n*L := by rw [he,Nat.mul_comm]
  have h2 := Nat.mul_le_mul_left n hL
  have hmul16 : 16*(L-1)*dn≤16*(n*L) := by
    rw [Nat.mul_assoc]
    omega
  have h3 : max 2 cap≤n+L := by omega
  have hwork := (range_values (nearBase n L) L).2.2.2
  unfold limit at hfit
  have hlarge : endAddr (out+7*E+10*(K+1)+K+3*E) C E+K≤header (nearBase n L) := by
    unfold endAddr repBase holdBase edgeBase header nearBase graphBase descriptor at *
    omega
  refine ⟨⟨?_,?_,by omega,?_⟩,by omega,hlarge,?_,by rw [hwork]; exact hfit⟩
  · unfold descriptor; omega
  · unfold graphBase at hout; omega
  · unfold header at hlarge; omega
  · intro h hh
    unfold outputBase vertexBase weightBase
    unfold graphBase descriptor header nearBase at *
    omega

#print axioms limit_fit
#print axioms layout
end AssemblyP1.CleanRAMOuterLayout
