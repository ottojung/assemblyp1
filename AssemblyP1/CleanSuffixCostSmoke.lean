import AssemblyP1.CleanSuffixChainCost

/-! Exhaustive finite regression of the actual suffix builder's remaining
chain-image coverage obligation and proved conditional write bound.
This is a test, not a discharge of the universal hypothesis. -/
namespace AssemblyP1.CleanSuffixCostSmoke
open CleanSuffixArrayBuild CleanSuffixAutomaton CleanSuffixExtend

variable {N : ℕ} [NeZero N]

def chain (a : Arr N) : ℕ → Fin N → List (Fin N)
  | 0, _ => []
  | f+1, p => if p=0 then [0] else p :: chain a f (a.get p).link

def checkStep (b : Build N) (c : Fin 4) : Bool :=
  let b' := step b c
  let old := chain b.store (b.len+1) b.last
  let new := chain b'.store (b'.len+1) b'.last
  let covered := new.all fun v =>
    v==0 || old.any fun u => (b'.store.get u).next c == some v
  covered && decide (b'.writes+new.length ≤ b.writes+old.length+3)

def checkAll (b : Build N) : List (Fin 4) → Bool
  | [] => true
  | c::cs => checkStep b c && checkAll (step b c) cs

def checkWord (xs : List (Fin 4)) : Bool :=
  letI : NeZero (2*xs.length+1) := ⟨by omega⟩
  checkAll (start : Build (2*xs.length+1)) xs &&
    decide ((build xs).writes≤3*xs.length+1)

def ternaryWord (h code : ℕ) : List (Fin 4) :=
  (List.range h).map fun i => ⟨code / 3^i % 3,by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
#guard (List.range 9).all fun h =>
  (List.range (3^h)).all fun code => checkWord (ternaryWord h code)

end AssemblyP1.CleanSuffixCostSmoke
