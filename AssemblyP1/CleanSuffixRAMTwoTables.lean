import AssemblyP1.CleanSuffixRAMLabelTables

/-! Construct both source threshold tables, with a single bucket build.
Use ordered, disjoint scratch regions. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMTwoTables
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanSuffixLinkThreshold CleanSuffixRAMForest CleanSuffixRAMLabelChoice CleanSuffixRAMLabelTables
open CleanRAMCopy (Outside)
variable {w K : ℕ}

theorem tables_runs (s : State w) (base heads next nodes edges M L : ℕ)
    (F : LinkForest K) (hr : Input s base heads next nodes edges M L)
    (h26 : regVal s 26=K) (hroot : F.root.val=0) (hlen : ∀ v,F.len v≤M)
    (hf : base+8*K≤ heads) (hh : heads+M+1≤ next) (hn : next+K≤ nodes)
    (hl : nodes+K≤ edges) (he : edges+K<2^w)
    (hm : ForestAt s base F) :
    ∃ t k,Runs CleanSuffixRAMLabelTables.code s t k ∧ k≤156*K+40*M+89 ∧
      ForestAt t base F ∧ (∀ v,LabelAt t nodes F (L-1) v) ∧
      (∀ v,LabelAt t edges F L v) ∧
      (∀ x,Outside x heads (M+1) → Outside x next K → Outside x nodes K →
        Outside x edges K → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hK := F.root.isLt
  obtain ⟨u,hu,_,hum,hub,huf,hubits⟩ :=
    CleanSuffixRAMBucketBuild.build_runs s base heads next M F
      ⟨hr.baseReg,hr.headsReg,hr.nextReg,h26,hr.maxLen⟩ hm hlen
      (by omega) (by omega) (by omega) (Or.inl hh) (Or.inl hf) (Or.inl (by omega))
  have hur : Input u base heads next nodes edges M L :=
    input_frame s u _ _ _ _ _ _ _ hr
      (fun r h=>congrArg Fin.val (run_frame hu (bucket_preserves r h)))
  obtain ⟨v,j,hv,hj,hvr,hvm,hvb,hvl,hvf,hvbits⟩ :=
    node_runs u base heads next nodes edges M L F hur hroot hlen
      (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl hn) hum hub
  obtain ⟨t,k,ht,hk,htm,_,htl,htf,htbits⟩ :=
    edge_runs v base heads next nodes edges M L F hvr hroot hlen
      (by omega) (by omega) (by omega) he
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hvm hvb
  have hrun : Runs CleanSuffixRAMLabelTables.code s t (1+(38*K+8*M+29)+(1+j+k)) := Runs.seq hu (Runs.seq hv ht)
  refine ⟨t,_,hrun,by omega,htm,?_,htl,?_,htbits.trans (hvbits.trans hubits)⟩
  · intro q
    unfold LabelAt
    rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by have := q.isLt; omega)]; have := q.isLt; omega)]
    exact hvl q
  · intro x hx hy hz ht'
    rw [htf _ ht',hvf _ hz,huf _ hx hy]

#print axioms tables_runs
end AssemblyP1.CleanSuffixRAMTwoTables
