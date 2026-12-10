import AssemblyP1.CleanSuffixRAMIndexSetup

/-! Complete the candidate's substring class index after suffix
construction. The only inputs are the constructor's actual state,
prefix array, read length and candidate height. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMIndexTail
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame
open CleanSuffixArrayBuild CleanSuffixLiveIndex CleanSuffixRAMForest
open CleanSuffixRAMLabelChoice CleanSuffixRAMIndexSetup
open CleanSuffixRAMBuildLoop (WordsAt)
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
variable {w N : ℕ} [NeZero N]

def code : Code := .seq (block (setup.map Arith.instr))
  (.seq CleanSuffixRAMLabelTables.code CleanSuffixRAMPositionTables.code)

theorem tables_preserves (r : Reg) (hr : CleanSuffixRAMPositionTables.keep r) :
    preserves r CleanSuffixRAMLabelTables.code := by
  rcases hr with h|h|h|h|h|h <;> subst r <;>
    simp [CleanSuffixRAMLabelTables.code,CleanSuffixRAMLabelTables.nodeCode,
      CleanSuffixRAMLabelTables.edgeCode,CleanSuffixRAMLabelTables.nodeSetup,
      CleanSuffixRAMLabelTables.edgeSetup,CleanSuffixRAMBucketBuild.code,
      CleanSuffixRAMBucketBuild.setup,CleanSuffixRAMBucketLoop.code,
      CleanSuffixRAMBucketStep.body,CleanSuffixRAMBucketStep.setup,
      CleanSuffixRAMBucketStep.writes,CleanSuffixRAMBucketStep.advance,
      CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,CleanRAMOutput.fillLoop,
      CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,
      CleanSuffixRAMLabelLoop.code,CleanSuffixRAMLabelBucket.body,
      CleanSuffixRAMLabelBucket.readHead,CleanSuffixRAMLabelBucket.advance,
      CleanSuffixRAMLabelChain.code,CleanSuffixRAMLabelStep.body,
      CleanSuffixRAMLabelStep.finishCode,CleanSuffixRAMLabelStep.addresses,
      CleanSuffixRAMLabelStep.finish,CleanSuffixRAMLabelRead.code,CleanSuffixRAMLabelRead.decode,
      CleanSuffixRAMFinishRead.fieldCode,CleanSuffixRAMFinishRead.fieldSetup,
      CleanSuffixRAMLabelChoice.code,flags,choose,rootCode,selfCode,parentCode,
      block,preserves,preservesInstr,Arith.instr]

set_option maxHeartbeats 1500000 in
theorem tail_runs (s : State w) (base inp pref L G : ℕ) (b : Build N) (hb : Valid b)
    (hr : CleanSuffixRAMBuildStep.Ready s base inp (pref+b.len+1) 0 b)
    (h28 : regVal s 28=L) (h29 : regVal s 29=G)
    (hc : G+L≤b.len+1) (hs : base+8*N≤pref)
    (hf : endAddr pref b.len b.live G<2^w)
    (hm : CleanSuffixRAMRedirect.MemFrame base b.store s.mem)
    (hp : WordsAt Fin.val s pref b.ends.toList) :
    ∃ t k,Runs code s t k ∧ k≤156*b.live+40*b.len+40*G+143 ∧
      regVal t 15=b.live ∧ regVal t 20=G ∧ regVal t 23=L ∧
      regVal t 25=endAddr pref b.len b.live G ∧ regVal t 31=regVal s 31 ∧
      IDsAt t (nodeOut pref b.len b.live) (List.ofFn (fun r : Fin G=>(positions b hb (L-1) G r).val)) ∧
      IDsAt t (edgeOut pref b.len b.live G) (List.ofFn (fun r : Fin G=>(positions b hb L G r).val)) ∧
      (∀ x,Outside x (heads pref b.len) (endAddr pref b.len b.live G-heads pref b.len) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  let M := b.len
  let K := b.live
  let F := liveForest b hb
  have hK := hb.1.n_pos
  have hKN := hb.1.n_le
  have haddr : pref+2*(M+1)+3*K+2*G<2^w := by
    unfold endAddr edgeOut nodeOut edges nodes next heads at hf
    dsimp [M,K]
    omega
  obtain ⟨u,hu,hur,hup,hu26,hum,hub⟩ := setup_runs s base inp pref L G b hr h28 h29 hf (by omega)
  have huF : ForestAt u base F := frame s u base F (from_build s base b hb hm) (fun i _=>congrFun hum _)
  obtain ⟨v,j,hv,hj,hvF,hvn,hve,hvf,hvb⟩ :=
    CleanSuffixRAMTwoTables.tables_runs u base (heads pref M) (next pref M) (nodes pref M K) (edges pref M K) M L F
      hur hu26 rfl (live_len_bound b hb)
      (by unfold heads; omega) (by unfold next; omega) (by unfold nodes; omega)
      (by unfold edges; omega) (by simp only [edges,nodes,next,heads]; omega) huF
  have hvInput := CleanSuffixRAMPositionTables.frame_input u v pref (edges pref M K) K L G hup
    (fun r h=>congrArg Fin.val (run_frame hv (tables_preserves r h)))
  have hvpref : WordsAt Fin.val v pref b.ends.toList := by
    intro i a ha
    have hi := (List.getElem?_eq_some_iff.mp ha).1
    have hi' : i<M+1 := by simpa [M,hb.2.2.1] using hi
    have hfit : pref+i<2^w := by omega
    rw [hvf _ (by unfold Outside heads; rw [encode_exact _ _ hfit]; omega)
      (by unfold Outside next heads; rw [encode_exact _ _ hfit]; omega)
      (by unfold Outside nodes next heads; rw [encode_exact _ _ hfit]; omega)
      (by unfold Outside edges nodes next heads; rw [encode_exact _ _ hfit]; omega),hum]
    exact hp i a ha
  have hnode : edges pref M K-K=nodes pref M K := by unfold edges; omega
  obtain ⟨t,ht,ht15,ht20,ht23,ht25,ht31,htn,hte,htf,htb⟩ :=
    CleanSuffixRAMPositionTables.positions_pair_runs v pref (edges pref M K) L G b hb hvInput hc
      (by rw [hnode]; unfold nodes next heads; omega) (by unfold edges; omega)
      (by simp only [edges,nodes,next,heads]; omega) hvpref (by rw [hnode]; exact hvn) hve
  refine ⟨t,1+23+(1+j+(40*G+29)),Runs.seq hu (Runs.seq hv ht),by omega,ht15,ht20,ht23,?_,?_,htn,hte,?_,htb.trans (hvb.trans hub)⟩
  · simpa [endAddr,edgeOut,nodeOut,Nat.add_assoc,show 2*G=G+G by omega] using ht25
  · rw [ht31]
    exact (congrArg Fin.val (run_frame hv (tables_preserves 31 (by simp [CleanSuffixRAMPositionTables.keep])))).trans
      (congrArg Fin.val (run_frame hu (by simp [CleanSuffixRAMIndexSetup.setup,block,preserves,preservesInstr,Arith.instr])))
  · intro x hx
    have hxo : x.val<heads pref M ∨ endAddr pref M K G≤x.val := by
      unfold Outside at hx
      unfold endAddr edgeOut nodeOut edges nodes next heads at *
      omega
    rw [htf _ (by simp only [Outside,nodeOut,endAddr,edgeOut,edges,nodes,next,heads,M,K] at hxo ⊢; omega),
    hvf _ (by simp only [Outside,endAddr,edgeOut,nodeOut,edges,nodes,next,heads,M,K] at hxo ⊢; omega)
      (by simp only [Outside,endAddr,edgeOut,nodeOut,edges,nodes,next,heads,M,K] at hxo ⊢; omega)
      (by simp only [Outside,endAddr,edgeOut,nodeOut,edges,nodes,next,heads,M,K] at hxo ⊢; omega)
      (by simp only [Outside,endAddr,edgeOut,nodeOut,edges,nodes,next,heads,M,K] at hxo ⊢; omega),hum]

#print axioms tail_runs
end AssemblyP1.CleanSuffixRAMIndexTail
