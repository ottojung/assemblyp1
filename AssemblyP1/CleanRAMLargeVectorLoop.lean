import AssemblyP1.CleanRAMLargeVectorBody
import AssemblyP1.CleanLargeScore

/-! The complete concrete weighted-vector scan. The three output
buffers have fixed reserved capacities 3E,2E,2E. The representative
buffer uses exactly its compact prefix. No repeated read-word
comparison or candidate genome construction occurs in the loop. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeVectorLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMDenseLookup CleanRAMArcLoop CleanObservedGraph CleanGraphPayload
open CleanRAMLargeCursor
open CleanRAMLargeEmitAll (repList repList_length)
open CleanRAMLargeEmit (edges_mem_frame flat_mem_frame flat_cons)
open CleanRAMReachMarks (boolWord)
open CleanRAMCopy (Outside)
open CleanBalanceScanRAM (FlatEdges recordOf)
open CleanRAMSparseAccum (FlatMem)
open CleanRAMAdjacencyLoop (SeqIds)
open CleanLargeCountVector CleanLargeScore CleanIntegerArithmetic
variable {w L K : ℕ}

def weighted (a : Array (Arc L K)) (m h : ℕ) (observed : Arc L K → ℕ)
    (xs : List (Fin a.size)) : Weighted L K :=
  xs.map fun i => (arcAt a i,roundDiv (h*observed (arcAt a i)) m)

@[simp] theorem weighted_length (a : Array (Arc L K)) (m h : ℕ)
    (observed : Arc L K → ℕ) (xs : List (Fin a.size)) :
    (weighted a m h observed xs).length=xs.length := by simp [weighted]

theorem rep_cons (flag : Arc L K → Bool) (e : Arc L K) (wt : ℕ) (ys : Weighted L K) :
    repPairs flag ((e,wt)::ys)=repList (flag e) wt e.entry.second++repPairs flag ys := by
  cases he : flag e <;> simp [repPairs,repList,he]

theorem rep_length_le (flag : Arc L K → Bool) (ys : Weighted L K) :
    (repPairs flag ys).length≤ys.length := by
  unfold repPairs
  rw [List.length_map]
  exact List.length_filter_le _ _

def finish (c : Cursor) (flag : Arc L K → Bool) (ys : Weighted L K) : Cursor :=
  ⟨c.edge+3*ys.length,c.hold+2*ys.length,c.rep+2*(repPairs flag ys).length,
    c.index+ys.length,c.left-ys.length,c.count+(repPairs flag ys).length,
    c.total+total ys,c.positive && allPositive ys⟩

@[simp] theorem finish_nil (c : Cursor) (flag : Arc L K → Bool) : finish c flag []=c := by
  cases c
  simp [finish,repPairs,total,allPositive]

theorem finish_cons (c : Cursor) (flag : Arc L K → Bool) (e : Arc L K) (wt : ℕ)
    (ys : Weighted L K) :
    finish c flag ((e,wt)::ys)=finish (next c wt (flag e)) flag ys := by
  simp only [finish,next,rep_cons,List.length_cons,List.length_append,repList_length,
    total,List.map_cons,List.sum_cons,allPositive,List.all_cons,Cursor.mk.injEq]
  simp only [Bool.and_assoc]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩

def code : Code := .loop 26 CleanRAMLargeVectorBody.code

theorem dense_before (s t : State w) (p edge : ℕ) (a : Array (Arc L K))
    (observed : Arc L K → ℕ) (flag : Arc L K → Bool)
    (hm : DenseAt s p a observed flag) (hp : p+2*capacity a≤edge) (hf : edge<2^w)
    (hframe : ∀ x : Word w,x.val<edge → t.mem x=s.mem x) :
    DenseAt t p a observed flag := by
  intro i
  have hi := id_lt_capacity a i
  constructor
  · rw [hframe _ (by rw [encode_exact _ _ (by omega)]; omega)]
    exact (hm i).1
  · rw [hframe _ (by rw [encode_exact _ _ (by omega)]; omega)]
    exact (hm i).2

set_option maxHeartbeats 1800000 in
theorem loop_runs (s : State w) (lo hi arc p m h : ℕ) (c : Cursor)
    (a : Array (Arc L K)) (xs : List (Fin a.size))
    (observed : Arc L K → ℕ) (flag : Arc L K → Bool)
    (hr : Ready s arc p m h c) (hleft : c.left=xs.length) (hseq : SeqIds c.index xs)
    (ha : ArcListAt s lo hi arc a.toList) (hm : DenseAt s p a observed flag)
    (hArc : arc+7*a.size≤c.edge) (hInput : hi≤c.edge)
    (hDense : p+2*capacity a+1≤c.edge)
    (he : c.edge+3*xs.length≤c.hold) (hh : c.hold+2*xs.length≤c.rep)
    (hf : c.rep+2*xs.length+1<2^w)
    (hidx : c.index+xs.length<2^w) (hc : c.count+xs.length<2^w)
    (htotal : c.total+h*xs.length<2^w)
    (hK : K≤2^w) (hmpos : 0 < m)
    (hsecond : ∀ j : Fin a.size,(arcAt a j).entry.second<2^w)
    (hthird : ∀ j : Fin a.size,(arcAt a j).entry.third<2^w)
    (hobs : ∀ j : Fin a.size,observed (arcAt a j) ≤ m)
    (hn : 2*h*m+m < 2^w) (hd : 2*m < 2^w) :
    let ys := weighted a m h observed xs
    ∃ t k,Runs code s t k ∧ k≤189*xs.length+1 ∧
      Ready t arc p m h (finish c flag ys) ∧
      FlatEdges t c.edge (recordOf ys) ∧
      FlatMem t c.hold (holdoutPairs ys) ∧
      FlatMem t c.rep (repPairs flag ys) ∧
      (∀ x,Outside x c.edge (3*xs.length) → Outside x c.hold (2*xs.length) →
        Outside x c.rep (2*(repPairs flag ys).length) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  induction xs generalizing s c with
  | nil =>
    refine ⟨s,1,Runs.done (hr.leftReg.trans (by simpa using hleft)),by simp,?_,
      trivial,?_,?_,fun _ _ _ _=>rfl,rfl⟩
    · simpa [weighted] using hr
    · intro i hi'; simp [weighted,holdoutPairs] at hi'
    · intro i hi'; simp [weighted,repPairs] at hi'
  | cons i xs ih =>
    let e := arcAt a i
    let wt := roundDiv (h*observed e) m
    let b := flag e
    let c' := next c wt b
    let ys := weighted a m h observed xs
    have hbit : boolWord (flag (arcAt a i)) ≤ 1 := bit_le _
    have hwt : wt≤h := CleanCounterWidth.roundDiv_le h _ m hmpos (hobs i)
    have hprod := Nat.mul_le_mul_left (2*h) (hobs i)
    have hsum : c.total+wt<2^w := by simp only [List.length_cons,Nat.mul_succ] at htotal; omega
    have hlen : (repPairs flag ys).length≤xs.length := by
      simpa only [ys,weighted_length] using rep_length_le flag ys
    have hrepLen : (repPairs flag (weighted a m h observed (i::xs))).length =
        boolWord b+(repPairs flag ys).length := by
      change (repPairs flag ((e,wt)::ys)).length=_
      rw [rep_cons,List.length_append,repList_length]
    simp only [List.length_cons,Nat.mul_succ] at he hh hf hidx hc htotal hleft
    obtain ⟨u,j,hu,hj,hur,hue,huh,hurp,huf,hub⟩ :=
      CleanRAMLargeVectorBody.body_runs s lo hi arc p m h c a i observed flag hr hseq.1.symm
        ha hm (by omega) (by omega) hK (hsecond i) (hthird i) ((hobs i).trans_lt (by omega))
        (by omega) hd (by omega) (by omega) (by omega) (by omega) (by omega) hsum
    have hu_before (x : Word w) (hx : x.val<c.edge) : u.mem x=s.mem x :=
      huf x (Or.inl hx) (Or.inl (by omega)) (Or.inl (by omega))
    have hua : ArcListAt u lo hi arc a.toList :=
      CleanRAMAdjacencyInit.arcs_before s u lo hi arc c.edge (c.rep+2-c.edge) a.toList ha
        (by simpa using hArc) hInput (by omega)
        (fun x hx=>huf x (by unfold Outside at *; omega)
          (by unfold Outside at *; omega) (by unfold Outside at *; omega))
    have hum := dense_before s u p c.edge a observed flag hm (by omega) (by omega) hu_before
    have hleft' : c'.left=xs.length := by dsimp [c',next,b,e]; omega
    have hseq' : SeqIds c'.index xs := hseq.2
    obtain ⟨t,k,ht,hk,htr,hte,hth,htrp,htf,htb⟩ :=
      ih u c' hur hleft' hseq' hua hum
        (by dsimp [c',next,b,e]; omega) (by dsimp [c',next,b,e]; omega)
        (by dsimp [c',next,b,e]; omega) (by dsimp [c',next,b,e]; omega)
        (by dsimp [c',next,b,e]; omega) (by dsimp [c',next,b,e]; omega)
        (by dsimp [c',next,b,e]; omega) (by dsimp [c',next,b,e]; omega)
        (by dsimp [c',next,b,e]; omega)
    have hgo : (s.get 26).val≠0 := by
      change regVal s 26≠0
      rw [hr.leftReg,hleft]
      omega
    have hheadEdge : FlatEdges t c.edge [(e.tail,e.head,wt)] := by
      apply edges_mem_frame u t _ _ hue
      intro q hq
      apply htf
      all_goals
        left
        rw [encode_exact _ _ (by simp at hq; omega)]
        simp at hq
        dsimp [c',next,b,e]
        omega
    have hheadHold : FlatMem t c.hold [(e.entry.third,wt)] := by
      apply flat_mem_frame u t _ _ huh
      intro q hq
      apply htf
      · right
        rw [encode_exact _ _ (by simp at hq; omega)]
        dsimp [c',next,b,e]
        omega
      · left
        rw [encode_exact _ _ (by simp at hq; omega)]
        simp at hq
        dsimp [c',next,b,e]
        omega
      · left
        rw [encode_exact _ _ (by simp at hq; omega)]
        simp at hq
        dsimp [c',next,b,e]
        omega
    have hheadRep : FlatMem t c.rep (repList b wt e.entry.second) := by
      apply flat_mem_frame u t _ _ hurp
      intro q hq
      rw [repList_length] at hq
      try dsimp [b,e] at hq
      apply htf
      · right
        rw [encode_exact _ _ (by omega)]
        dsimp [c',next,b,e]
        omega
      · right
        rw [encode_exact _ _ (by omega)]
        dsimp [c',next,b,e]
        omega
      · left
        rw [encode_exact _ _ (by omega)]
        dsimp [c',next,b,e]
        omega
    refine ⟨t,1+j+k,Runs.more hgo hu ht,?_,?_,?_,?_,?_,?_,htb.trans hub⟩
    · simp only [List.length_cons]; omega
    · change Ready t arc p m h (finish c flag ((e,wt)::ys))
      rw [finish_cons]
      exact htr
    · change FlatEdges t c.edge ((e.tail,e.head,wt)::recordOf ys)
      exact ⟨hheadEdge.1,hheadEdge.2.1,hheadEdge.2.2.1,hte⟩
    · change FlatMem t c.hold ((e.entry.third,wt)::holdoutPairs ys)
      exact flat_cons t _ _ _ hheadHold hth
    · change FlatMem t c.rep (repPairs flag ((e,wt)::ys))
      rw [rep_cons]
      cases hb : b
      · have heq : flag e=false := hb
        have hp : c'.rep=c.rep := by simp [c',next,hb,boolWord]
        rw [hp] at htrp
        simpa [repList,heq] using htrp
      · have heq : flag e=true := hb
        have hp : c'.rep=c.rep+2 := by simp [c',next,hb,boolWord]
        rw [hp] at htrp
        have hhead : FlatMem t c.rep [(wt,e.entry.second)] := by simpa [repList,hb] using hheadRep
        simpa [repList,heq] using flat_cons t c.rep _ _ hhead htrp
    · intro x hx hy hz
      rw [hrepLen] at hz
      dsimp [b,e] at hz
      simp only [List.length_cons] at hx hy
      have hte' : Outside x c'.edge (3*xs.length) := by unfold Outside at *; dsimp [c',next,b,e]; omega
      have hth' : Outside x c'.hold (2*xs.length) := by unfold Outside at *; dsimp [c',next,b,e]; omega
      have htr' : Outside x c'.rep (2*(repPairs flag ys).length) := by unfold Outside at *; dsimp [c',next,b,e]; omega
      rw [htf x hte' hth' htr',huf x (by unfold Outside at *; omega)
        (by unfold Outside at *; omega) (by unfold Outside at *; omega)]

#print axioms loop_runs
end AssemblyP1.CleanRAMLargeVectorLoop
