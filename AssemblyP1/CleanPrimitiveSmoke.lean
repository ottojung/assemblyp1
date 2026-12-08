import AssemblyP1.CleanGraphGuard
import AssemblyP1.CleanSuffixLiveIndex
namespace AssemblyP1.CleanPrimitiveSmoke
open AssemblyP1.CleanSuffixArrayBuild AssemblyP1.CleanSuffixLiveIndex
open AssemblyP1.CleanDenseAdjacency AssemblyP1.CleanDenseConnectivity AssemblyP1.CleanStackEuler

def binaryWords : Nat → List (List (Fin 4))
  | 0 => [[]]
  | k+1 => (binaryWords k).flatMap fun xs => [0::xs,1::xs]

def checkText (xs : List (Fin 4)) : Bool :=
  let b := build xs
  let hb := (build_valid xs).1
  (List.range xs.length).all fun k =>
    let l := k+1
    let G := xs.length+1-l
    let ids := positions b hb l G
    (List.finRange G).all fun i =>
      (List.finRange G).all fun j =>
        (ids i == ids j) == ((xs.drop i.val).take l == (xs.drop j.val).take l)

#guard (List.range 9).all fun k => (binaryWords k).all checkText

def tail : Fin 4 → Fin 3 := fun i => if i.val<2 then 0 else if i.val=2 then 1 else 2
def head : Fin 4 → Fin 3 := fun i => if i.val=0 then 1 else if i.val=1 then 2 else 0
#guard connected tail head
#guard connected (fun _ : Fin 2 => (0 : Fin 2)) (fun i => i)
#guard !(connected (fun i : Fin 2 => i) (fun i => i))
#guard let g := egraph tail head (fun _ => 2)
      let r := run g (init g 0) 17
      (r.outRev.map Fin.val == [1,3,1,3,0,2,0,2]) && (r.rem.toList == [0,0,0,0])

end AssemblyP1.CleanPrimitiveSmoke
