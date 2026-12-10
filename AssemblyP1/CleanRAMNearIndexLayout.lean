import AssemblyP1.CleanRAMNearIndexFull
import AssemblyP1.CleanSuffixRAMIndexSource
import AssemblyP1.CleanRAMNearPreparedCandidate

/-! Uniform fixed scratch allocation after the prepared evaluator's
region. The size follows from the candidate height bound, not the
unknown truth length. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearIndexLayout
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanRAMCopy (Outside)
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMNearPrepare CleanRAMNearRegion CleanRAMNearIndexFull
open CleanSuffixArrayBuild CleanSuffixLiveIndex CleanCircularMatcher
open CleanNearIndex CleanConcreteComposition ResearchQuestions

def indexBase (base L : ℕ) := prepEnd base L
def indexLimit (base L : ℕ) := indexBase base L+106*L+32
def streamBase (base L : ℕ) := indexLimit base L
def workEnd (base L : ℕ) := streamBase base L+3*L

theorem layout (base L G : ℕ) (hL : 1≤L) (_hG : L≤G) (hh : G≤2*L) :
    let M := G+L-1
    let N := 2*M+1
    CleanSuffixRAMIndexSetup.endAddr (indexBase base L+M+8*N) M N G+4*N+G
      ≤ indexLimit base L := by
  simp only [CleanSuffixRAMIndexSetup.endAddr,CleanSuffixRAMIndexSetup.edgeOut,
    CleanSuffixRAMIndexSetup.nodeOut,CleanSuffixRAMIndexSetup.edges,CleanSuffixRAMIndexSetup.nodes,
    CleanSuffixRAMIndexSetup.next,CleanSuffixRAMIndexSetup.heads,indexLimit]
  omega

theorem addresses (base L : ℕ) :
    base+2*L≤ indexBase base L ∧
    prepEnd base L≤ indexBase base L ∧
    indexBase base L+3*L≤ streamBase base L ∧
    streamBase base L+3*L=workEnd base L := by
  simp [indexBase,indexLimit,streamBase,workEnd,prepEnd,repIDBase,cellBase,itemBase,endAddr,spillBase]
  omega

theorem index_runs {w : ℕ} (s : State w) (D : DNAGenome) (base L : ℕ)
    (hL : 1≤L) (hG : L≤D.len) (hh : D.len≤2*L)
    (h20 : regVal s 20=base) (h21 : regVal s 21=indexBase base L)
    (h22 : regVal s 22=D.len) (h23 : regVal s 23=L) (h31 : regVal s 31=base)
    (hf : workEnd base L<2^w) (hD : ReadAt s base D.sym) :
    let I := indexer minStart L D
    ∃ t k ep rp,Runs CleanRAMNearIndexFull.code s t k ∧ k≤2827*D.len+697 ∧
      regVal t 25=ep ∧ regVal t 27=I.capacity ∧ regVal t 28=D.len ∧
      regVal t 30=rp ∧ regVal t 31=base ∧ regVal t 18=I.representatives.length ∧
      indexBase base L≤ep ∧ ep+D.len≤ indexLimit base L ∧
      indexBase base L≤rp ∧ rp+D.len≤ indexLimit base L ∧
      IDsAt t ep (List.ofFn fun r=>(I.ids r).val) ∧
      IDsAt t rp I.representatives ∧
      (∀ j,j<(circularText D L).length →
        t.mem (encode w (indexBase base L+j))=encode w ((circularText D L)[j]!.val)) ∧
      (∀ x,Outside x (indexBase base L) (indexLimit base L-indexBase base L) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  let dst := indexBase base L
  let xs := circularText D L
  let : NeZero (2*xs.length+1) := ⟨by omega⟩
  let b := build xs
  let M := xs.length
  let K := b.live
  let pref := dst+M+8*(2*M+1)
  let finish := CleanSuffixRAMIndexSetup.endAddr pref M K D.len
  have hlen : M=D.len+L-1 := circularText_len D L
  have hK : K≤2*M+1 := (build_valid xs).1.1.n_le
  have hlim := layout base L D.len hL hG hh
  dsimp only at hlim
  have hlim' : finish+4*K+D.len≤ indexLimit base L := by
    simp only [finish,pref,CleanSuffixRAMIndexSetup.endAddr,CleanSuffixRAMIndexSetup.edgeOut,
      CleanSuffixRAMIndexSetup.nodeOut,CleanSuffixRAMIndexSetup.edges,CleanSuffixRAMIndexSetup.nodes,
      CleanSuffixRAMIndexSetup.next,CleanSuffixRAMIndexSetup.heads]
    simp only [CleanSuffixRAMIndexSetup.endAddr,CleanSuffixRAMIndexSetup.edgeOut,
      CleanSuffixRAMIndexSetup.nodeOut,CleanSuffixRAMIndexSetup.edges,CleanSuffixRAMIndexSetup.nodes,
      CleanSuffixRAMIndexSetup.next,CleanSuffixRAMIndexSetup.heads] at hlim
    dsimp [dst]
    omega
  have hfit : indexLimit base L<2^w := by
    unfold workEnd streamBase at hf
    omega
  obtain ⟨t,k,ht,hk,hep,_,hcap,hh',hrp,hsrc,htext,he,hR,_,hr,hframe,hbits⟩ :=
    CleanRAMNearIndexFull.index_runs s D base dst L hL hG h20 h21 h22 h23 h31
      (by have := (addresses base L).1; omega) (lt_of_le_of_lt hlim hfit) hD
  have hlow : dst+D.len≤ finish := by
    simp only [finish,pref,CleanSuffixRAMIndexSetup.endAddr,CleanSuffixRAMIndexSetup.edgeOut,
      CleanSuffixRAMIndexSetup.nodeOut,CleanSuffixRAMIndexSetup.edges,CleanSuffixRAMIndexSetup.nodes,
      CleanSuffixRAMIndexSetup.next,CleanSuffixRAMIndexSetup.heads]
    omega
  have hep' : finish-D.len=CleanSuffixRAMIndexSetup.edgeOut pref M K D.len := by
    simp only [finish,CleanSuffixRAMIndexSetup.endAddr]; omega
  refine ⟨t,k,finish-D.len,finish+4*K,ht,hk,hep,hcap,hh',hrp,hsrc,hR,
    by omega,by omega,by omega,hlim',?_,hr,htext,?_,hbits⟩
  · rw [hep']
    exact he
  · intro x hx
    apply hframe
    change Outside x dst (finish+4*K+D.len-dst)
    unfold Outside at *
    omega

#print axioms layout
#print axioms index_runs
end AssemblyP1.CleanRAMNearIndexLayout
