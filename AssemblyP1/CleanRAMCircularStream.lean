import AssemblyP1.CleanRAMLocalItemsSource

/-! The checked streaming RAM program supplies exactly the circular
matcher state IDs consumed by local-item construction. The skipped
prefix is represented by an address offset, not by a new array copy. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMCircularStream
open CleanRAMMachine CleanRAMArithmetic
open CleanRAMStreamStep5 CleanRAMStreamRows
open CleanRAMLocalItemsSource
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open CleanCircularMatcher CleanACStream CleanDictionaryMatcher
open ResearchQuestions

theorem circular_stream_runs {w : ℕ} (s : State w) (m : Matcher)
    (D : DNAGenome) (L rowBase textBase outBase : ℕ)
    (hL : 0<L)
    (hcnt : regVal s cntR=D.len+L-1)
    (hptr : regVal s ptrR=textBase) (hout : regVal s outR=outBase)
    (hst : regVal s stR=0) (hone : regVal s oneR=1)
    (hrow : regVal s rowBaseR=rowBase)
    (hrows : RowsLay s.mem rowBase m.rows.size m.rows)
    (htext : ∀ j, j<(circularText D L).length →
      s.mem (addr (textBase+j))=addr ((circularText D L)[j]!.val))
    (hrw : rowBase+5*m.rows.size≤2^w)
    (htw : textBase+D.len+L-1<2^w)
    (how : outBase+D.len+L-1<2^w)
    (hdt : RangeDisjoint textBase (D.len+L-1) outBase (D.len+L-1))
    (hdr : RangeDisjoint rowBase (5*m.rows.size) outBase (D.len+L-1)) :
    ∃ t,Runs code s t (26*(D.len+L-1)+1) ∧
      IDsAt t (outBase+(L-1)) (stateList m D L) ∧
      (∀ b : Word w,Outside b outBase (D.len+L-1) → t.mem b=s.mem b) ∧
      t.bits=s.bits := by
  have hlen := circularText_len D L
  have htw' : textBase+(circularText D L).length<2^w := by rw [hlen]; omega
  have how' : outBase+(circularText D L).length<2^w := by rw [hlen]; omega
  obtain ⟨t,ht,htb,_,hs,_,_,hf⟩ :=
    stream_runs s m.rows m.rows.size rowBase textBase outBase 0 (circularText D L)
      hrows.1 (by rw [hlen]; exact hcnt) hptr hout hst hone hrow hrows htext hrw htw' how'
      (by rw [hlen]; exact hdt) (by rw [hlen]; exact hdr)
  refine ⟨t,by rwa [hlen] at ht,?_,?_,htb⟩
  · intro i hi
    have hi' : i<D.len := by rwa [stateList_length m D L hL] at hi
    have hj : L-1+i<(circularText D L).length := by rw [hlen]; omega
    have hslen := statesFrom_length m.rows 0 (circularText D L)
    have hj' : L-1+i<(statesFrom m.rows 0 (circularText D L)).length := by rwa [hslen]
    have hval : (stateList m D L)[i] = (statesFrom m.rows 0 (circularText D L))[L-1+i]! := by
      have hdrop : i < ((statesFrom m.rows 0 (circularText D L)).drop (L-1)).length := hi
      change ((statesFrom m.rows 0 (circularText D L)).drop (L-1))[i]'(hdrop) = _
      rw [List.getElem_drop]
      exact (getElem!_pos (statesFrom m.rows 0 (circularText D L)) (L-1+i) hj').symm
    rw [hval,Nat.add_assoc]
    exact hs _ hj
  · intro b hb
    apply hf
    simpa [Outside,hlen] using hb

#print axioms circular_stream_runs
end AssemblyP1.CleanRAMCircularStream

