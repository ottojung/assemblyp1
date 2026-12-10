import AssemblyP1.CleanRAMArcBody

/-! Fixed scan of all compact edges, returning exactly the source
arcList (not merely a graph isomorphism). -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMArcLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMArcBody CleanRAMArcStore CleanRAMGraphCompactLoop
open CleanRAMDictionaryBlock (DictAt)
open CleanFixedTrie CleanObservedGraph CleanVertexIndex ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def ArcListAt (s : State w) (lo hi dst : ℕ) : List (Arc L K) → Prop
  | [] => True
  | e::es => ArcAt s lo hi dst e ∧ ArcListAt s lo hi (dst+7) es

def code : Code := .loop 27 CleanRAMArcBody.body

theorem arc_frame (s t : State w) (lo hi dst : ℕ) (e : Arc L K)
    (h : ArcAt s lo hi dst e)
    (hf : ∀ i<7,t.mem (encode w (dst+i))=s.mem (encode w (dst+i)))
    (hr : ∀ i,lo≤ i → i< hi → t.mem (encode w i)=s.mem (encode w i)) :
    ArcAt t lo hi dst e :=
  ⟨edge_frame s t lo hi dst (e.word,e.entry) h.1 (fun i hi=>hf i (by omega)) hr,
    (hf 5 (by decide)).trans h.2.1,(hf 6 (by decide)).trans h.2.2⟩

theorem arcs_length (d : Dictionary) (es : List (E L))
    (hall : ∀ p∈es,∃ e,arc? d p=some e) :
    (es.filterMap (arc? d)).length=es.length := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨e,he⟩ := hall p (by simp)
    simp [he,ih (fun p hp=>hall p (by simp [hp]))]

set_option maxHeartbeats 1000000 in
theorem loop_runs (s : State w) (root alloc lo src dst readLo readHi : ℕ)
    (ps : List (E L)) (d : Dictionary) (S : Finset ℕ)
    (hr : CleanRAMArcBody.Ready s root alloc src dst L ps.length)
    (hD : DictAt s root lo alloc d S) (hvalid : d.Valid)
    (hc : EdgeListAt s readLo readHi src ps)
    (hall : ∀ p∈ps,∃ e,arc? d p=some e)
    (hL : 2≤L) (hsep : src+5*ps.length≤ dst) (hread : readHi≤ dst) (halloc : alloc≤ dst)
    (hf : dst+7*ps.length<2^w) :
    ∃ t k,Runs code s t k ∧ k≤(26*(L-1)+200)*ps.length+1 ∧
      CleanRAMArcBody.Ready t root alloc (src+5*ps.length) (dst+7*ps.length) L 0 ∧
      DictAt t root lo alloc d S ∧ ArcListAt t readLo readHi dst (ps.filterMap (arc? d)) ∧
      (∀ a,Outside a dst (7*ps.length) → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  induction ps generalizing s src dst with
  | nil => exact ⟨s,1,Runs.done hr.count,by simp,by simpa using hr,hD,trivial,fun _ _=>rfl,rfl⟩
  | cons p ps ih =>
    simp only [List.length_cons] at hsep hf
    obtain ⟨e,he⟩ := hall p (by simp)
    obtain ⟨u,j,hu,hj,hur,huD,hua,huf,hub⟩ :=
      body_runs s root alloc lo src dst ps.length readLo readHi p d S e hr hD hvalid hc.1 he hL
        (by omega) hread halloc (by omega)
    have htail := CleanRAMVertexBuildLoop.edges_before s u readLo readHi (src+5) dst 7 ps hc.2
      (by omega) hread (by omega) huf
    obtain ⟨t,k,ht,hk,htr,htD,hta,htf,htb⟩ :=
      ih u (src+5) (dst+7) hur huD htail (fun p hp=>hall p (by simp [hp]))
        (by omega) (by omega) (by omega) (by omega)
    have hgo : (s.get 27).val≠0 := by change regVal s 27≠0; rw [hr.count]; simp
    refine ⟨t,1+j+k,Runs.more hgo hu ht,?_,?_,htD,?_,?_,htb.trans hub⟩
    · simp only [List.length_cons,Nat.mul_succ]; omega
    · convert htr using 1 <;> simp only [List.length_cons,Nat.mul_succ] <;> omega
    · simp only [List.filterMap_cons,he]
      refine ⟨?_,hta⟩
      apply arc_frame u t readLo readHi dst e hua
      · intro i hi
        apply htf
        left
        rw [encode_exact _ _ (by omega)]
        omega
      · intro i _ hi
        apply htf
        left
        rw [encode_exact _ _ (by omega)]
        omega
    · intro a ha
      simp only [List.length_cons] at ha
      rw [htf _ (by unfold Outside at *; omega),huf _ (by unfold Outside at *; omega)]

#print axioms loop_runs
end AssemblyP1.CleanRAMArcLoop
