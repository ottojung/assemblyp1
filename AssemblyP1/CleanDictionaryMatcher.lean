import AssemblyP1.CleanTrieHistogram
import AssemblyP1.CleanACStream

/-! Executable dictionary and matcher pipeline. The trie histogram,
flatten node count, AC table algorithm (under the label contract) and
terminal scan have separate proofs. This module exercises their actual
composition; the flatten label contract is not yet proved here. -/
namespace AssemblyP1.CleanDictionaryMatcher
open CleanFixedTrie CleanTrieFlatten CleanACBuild CleanACStream

structure Matcher where
  rows : Array Row
  terminal : Array (Option Entry)

def fromDictionary (d : Dictionary) : Matcher :=
  let flat := (flatten d.root).toArray
  let rows := buildRows (fun i => (flat[i]!).1) flat.size
  ⟨rows,flat.map Prod.snd⟩

def run (m : Matcher) (text : List Letter) : List (Option Entry) :=
  if m.rows.isEmpty then text.map (fun _ => none)
  else matchesFrom m.rows m.terminal 0 text

def expected (d : Dictionary) (L : ℕ) (text : List Letter) : List (Option Entry) :=
  (List.range text.length).map (fun i =>
    if L≤ i+1 then lookup d.root ((text.take (i+1)).drop (i+1-L)) else none)

def words (alphabet : List Letter) : ℕ → List (List Letter)
  | 0 => [[]]
  | k+1 => alphabet.flatMap (fun a => (words alphabet k).map (a::·))

/-- No probabilistic claims from these regressions: they catch concrete
indexing and terminal-assignment errors in the executable composition. -/
def regression (L : ℕ) (ws texts : List (List Letter)) : Bool :=
  let d := build (ws.map (fun w => (Block.third,w)))
  let m := fromDictionary d
  texts.all (fun t => run m t==expected d L t)

#eval regression 2 [[0,0],[0,1],[1,0]] (words [0,1] 6)
#eval regression 3 [[0,0,1],[0,1,0],[1,0,0],[1,1,1]] (words [0,1] 8)
#eval regression 3 (words [0,1,2,3] 3) (words [0,1,2,3] 5)
#eval regression 2 [] (words [0,1] 4)

end AssemblyP1.CleanDictionaryMatcher
