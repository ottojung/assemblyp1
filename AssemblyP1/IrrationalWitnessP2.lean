import AssemblyP1.IrrationalOptimizerWitness
import AssemblyP1.P2

namespace AssemblyP1.IrrationalWitnessP2
open IrrationalOptimizerWitness SourceFaithfulIs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem truth_p2 : P2 truth.len_pos 3 truth.sym := by
  change P2 (G:=6) (by decide) 3 (![0,0,0,1,0,1] : Fin 6 → Fin 4)
  unfold P2 mkGenome
  decide

#print axioms truth_p2
end AssemblyP1.IrrationalWitnessP2
