import AssemblyP1.CleanRAMLargeEvalSetup
import AssemblyP1.CleanRAMSelection

/-! The controller's persistent descriptor uses fixed addressed words.
All load/store operations use the existing charged spill code. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeControlMem
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMSpill
open CleanRAMCopy (Outside)
variable {w : ℕ}

def ValuesAt (s : State w) (base off : ℕ) (vs : List ℕ) : Prop :=
  ∀ j : Fin vs.length,s.mem (encode w (base+off+j.val))=encode w (vs.get j)

def RegValues (s : State w) (rs : List Reg) (vs : List ℕ) : Prop :=
  rs.map (regVal s)=vs

theorem value_at (s : State w) (base off : ℕ) (vs : List ℕ)
    (hm : ValuesAt s base off vs) (j : ℕ) (hj : j<vs.length) :
    s.mem (encode w (base+off+j))=encode w vs[j] := hm ⟨j,hj⟩

theorem values_frame (s t : State w) (base off : ℕ) (vs : List ℕ)
    (hm : ValuesAt s base off vs)
    (hf : ∀ j<vs.length,t.mem (encode w (base+off+j))=s.mem (encode w (base+off+j))) :
    ValuesAt t base off vs := by
  intro j
  rw [hf _ j.isLt]
  exact hm j

theorem values_before (s t : State w) (base off edge : ℕ) (vs : List ℕ)
    (hm : ValuesAt s base off vs) (hsep : base+off+vs.length≤edge) (hf : edge<2^w)
    (hframe : ∀ x : Word w,x.val<edge → t.mem x=s.mem x) :
    ValuesAt t base off vs := by
  apply values_frame s t base off vs hm
  intro j hj
  apply hframe
  rw [encode_exact _ _ (by omega)]
  omega

theorem load_runs (s : State w) (base off : ℕ) (rs : List Reg) (vs : List ℕ)
    (hb : regVal s 31=base) (hf : base+off+rs.length<2^w)
    (hregs : ∀ r∈rs,r≠30 ∧ r≠31) (hnd : rs.Nodup)
    (hlen : rs.length=vs.length) (hvs : ∀ v∈vs,v<2^w)
    (hm : ValuesAt s base off vs) :
    ∃ t,Runs (restoreCode off rs) s t (8*rs.length+1) ∧
      RegValues t rs vs ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      (∀ r,r≠30 → r∉rs → regVal t r=regVal s r) := by
  obtain ⟨t,ht,hval,htm,htb,hreg⟩ := restore_runs s base off rs hb hf hregs hnd
  refine ⟨t,ht,?_,htm,htb,fun r h30 hr=>congrArg Fin.val (hreg r h30 hr)⟩
  apply List.ext_getElem
  · simpa using hlen
  · intro j hj hj'
    have hjr : j<rs.length := by simpa using hj
    have h := congrArg Fin.val (hval ⟨j,hjr⟩)
    change regVal t rs[j]=(s.mem (encode w (base+off+j))).val at h
    rw [value_at s base off vs hm j hj',encode_exact _ _ (hvs _ (List.getElem_mem hj'))] at h
    simpa using h

theorem store_runs (s : State w) (base off : ℕ) (rs : List Reg) (vs : List ℕ)
    (hb : regVal s 31=base) (hf : base+off+rs.length<2^w)
    (hregs : ∀ r∈rs,r≠30) (hr : RegValues s rs vs) :
    ∃ t,Runs (saveCode off rs) s t (8*rs.length+1) ∧
      ValuesAt t base off vs ∧
      (∀ x : Word w,Outside x (base+off) rs.length → t.mem x=s.mem x) ∧
      t.bits=s.bits ∧ (∀ r,r≠30 → regVal t r=regVal s r) := by
  obtain ⟨t,ht,hval,hframe,htb,hreg⟩ := save_runs s base off rs hb hf hregs
  refine ⟨t,ht,?_,hframe,htb,fun r h30=>congrArg Fin.val (hreg r h30)⟩
  subst vs
  intro j
  have hj : j.val<rs.length := by simpa using j.isLt
  have he := hval ⟨j.val,hj⟩
  rw [he]
  apply Fin.ext
  simp only [List.get_eq_getElem,List.getElem_map]
  exact (encode_exact _ _ (s.get rs[j.val]).isLt).symm

#print axioms load_runs
#print axioms store_runs
end AssemblyP1.CleanRAMLargeControlMem
