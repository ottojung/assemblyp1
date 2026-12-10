import AssemblyP1.CleanRAMLargeCursor

/-! One complete concrete weighted-vector iteration. The same computed
weight is used for the balance, filter, score and total; the proof does
not assume a successful candidate. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeVectorBody
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMDenseLookup CleanRAMArcLoop CleanObservedGraph CleanGraphPayload
open CleanRAMLargeCursor
open CleanRAMLargeEmitAll (repList repList_length)
open CleanRAMReachMarks (boolWord)
open CleanRAMCopy (Outside)
open CleanBalanceScanRAM (FlatEdges)
open CleanRAMSparseAccum (FlatMem)
open CleanIntegerArithmetic
variable {w L K : ℕ}

def code : Code := .seq CleanRAMLargeWeight.code
  (.seq CleanRAMLargeEmitAll.code CleanRAMLargeCursor.code)

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

theorem fixed_preserves (r : Reg) (h : r∈[(14 : Reg),16,17,18,24,27,28,29]) :
    preserves r code := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem body_runs (s : State w) (lo hi arc p m h : ℕ) (c : Cursor)
    (a : Array (Arc L K)) (i : Fin a.size)
    (observed : Arc L K → ℕ) (flag : Arc L K → Bool)
    (hr : Ready s arc p m h c) (hi' : c.index=i.val)
    (ha : ArcListAt s lo hi arc a.toList) (hm : DenseAt s p a observed flag)
    (haFit : arc+7*a.size<2^w) (hpFit : p+2*capacity a+1<2^w)
    (hK : K≤2^w) (hsecond : (arcAt a i).entry.second<2^w)
    (hthird : (arcAt a i).entry.third<2^w) (hobs : observed (arcAt a i)<2^w)
    (hn : 2*h*observed (arcAt a i)+m<2^w) (hd : 2*m<2^w)
    (he : c.edge+3≤c.hold) (hh : c.hold+2≤c.rep) (hf : c.rep+2<2^w)
    (hidx : c.index+1<2^w) (hc : c.count+1<2^w)
    (htotal : c.total+roundDiv (h*observed (arcAt a i)) m<2^w) :
    let e := arcAt a i
    let weight := roundDiv (h*observed e) m
    ∃ t k,Runs code s t k ∧ k≤188 ∧ Ready t arc p m h (next c weight (flag e)) ∧
      FlatEdges t c.edge [(e.tail,e.head,weight)] ∧
      FlatMem t c.hold [(e.entry.third,weight)] ∧
      FlatMem t c.rep (repList (flag e) weight e.entry.second) ∧
      (∀ p',Outside p' c.edge 3 → Outside p' c.hold 2 →
        Outside p' c.rep (2*boolWord (flag e)) → t.mem p'=s.mem p') ∧ t.bits=s.bits := by
  dsimp only
  let e := arcAt a i
  let weight := roundDiv (h*observed e) m
  obtain ⟨u,hu,hu7,hu8,hu11,hu9,hu10,hu13,hum,hub⟩ :=
    CleanRAMLargeWeight.weight_runs s lo hi arc p h m a i observed flag hr.arcReg hr.payloadReg
      (hr.indexReg.trans hi') hr.heightReg hr.trainReg ha hm haFit hpFit hK hsecond hthird hobs hn hd
  have hur : Ready u arc p m h c := by
    apply ready_frame s u arc p m h c hr
    intro r hh _ _
    exact congrArg Fin.val (run_frame hu (CleanRAMLargeWeight.code_preserves r hh))
  obtain ⟨v,j,hv,hj,hve,hvh,hvp,hvf,hvb,hvr⟩ := CleanRAMLargeEmitAll.emit_all_runs
    u c.edge c.hold c.rep weight e.entry.third e.entry.second e.tail e.head (flag e)
    hur.edgeReg hur.holdReg hur.repReg hu8 hu11 hu7 hu9 hu10 hu13 he hh hf
  have hvready : Ready v arc p m h c := by
    apply ready_frame u v arc p m h c hur
    intro r _ h30 h31
    exact congrArg Fin.val (hvr r h30 h31)
  have hv7 : regVal v 7=weight :=
    (congrArg Fin.val (hvr 7 (by decide) (by decide))).trans hu7
  have hv13 : regVal v 13=boolWord (flag e) :=
    (congrArg Fin.val (hvr 13 (by decide) (by decide))).trans hu13
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs v arc p m h c weight (flag e) hvready hv7 hv13
    (by omega) (by omega) hf hidx hc htotal
  refine ⟨t,1+89+(1+j+29),Runs.seq hu (Runs.seq hv ht),by omega,htr,?_,?_,?_,?_,
    htb.trans (hvb.trans hub)⟩
  · exact CleanRAMLargeEmit.edges_mem_frame v t _ _ hve (fun _ _=>congrFun htm _)
  · exact CleanRAMLargeEmit.flat_mem_frame v t _ _ hvh (fun _ _=>congrFun htm _)
  · exact CleanRAMLargeEmit.flat_mem_frame v t _ _ hvp (fun _ _=>congrFun htm _)
  · intro p' h1 h2 h3
    rw [htm,hvf p' h1 h2 h3,hum]

#print axioms fixed_preserves
#print axioms body_runs
end AssemblyP1.CleanRAMLargeVectorBody
