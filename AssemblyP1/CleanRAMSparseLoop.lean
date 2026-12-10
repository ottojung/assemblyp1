import AssemblyP1.CleanRAMSparseAccum

/-! Complete fixed sparse accumulator loop. Nonnegative remaining sums
bound every intermediate product and prefix, so a total bound suffices.
The input pairs and shared log region are read-only throughout. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace AssemblyP1.CleanRAMSparseLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMSparseAccum
open CleanSparseCoverageScore CleanCappedScore CleanRAMCallSites

def mass (xs : List (ℕ × ℕ)) : ℕ := (xs.map Prod.fst).sum
def dot (logs : ℕ → ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  (xs.map (fun p => p.1 * logs p.2)).sum

@[simp] theorem mass_cons (p : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    mass (p::xs)=p.1+mass xs := rfl

@[simp] theorem dot_cons (logs : ℕ → ℕ) (p : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    dot logs (p::xs)=p.1*logs p.2+dot logs xs := rfl

theorem dot_cast (logs : ℕ → ℕ) (xs : List (ℕ × ℕ)) :
    (dot logs xs : ℤ)=(xs.map (fun p => (p.1:ℤ)*(logs p.2:ℤ))).sum := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [dot_cons,Nat.cast_add,Nat.cast_mul,ih]

theorem accumulate_eq (logs : ℕ → ℕ) (xs : List (ℕ × ℕ)) :
    accumulate logs xs=(mass xs,(dot logs xs:ℤ)) := by
  rw [accumulate_spec,dot_cast]
  rfl

theorem flat_head {w : ℕ} (s : State w) (cur : ℕ) (p : ℕ × ℕ)
    (ys : List (ℕ × ℕ)) (hf : FlatMem s cur (p::ys)) :
    s.mem (encode w cur)=encode w p.1 ∧ s.mem (encode w (cur+1))=encode w p.2 := by
  have hh := hf 0 (by simp)
  change s.mem (encode w cur)=encode w p.1 ∧ s.mem (encode w (cur+1))=encode w p.2 at hh
  exact hh

theorem flat_tail {w : ℕ} (s : State w) (cur : ℕ) (p : ℕ × ℕ)
    (ys : List (ℕ × ℕ)) (hf : FlatMem s cur (p::ys)) :
    FlatMem s (cur+2) ys := by
  intro i hi
  have h := hf (i+1) (by simpa using Nat.succ_lt_succ hi)
  have he : cur+2*(i+1)=cur+2+2*i := by omega
  rw [he] at h
  exact h

structure Ready {w : ℕ} (cur logBase m d : ℕ) (xs : List (ℕ × ℕ))
    (s : State w) : Prop where
  remaining : regVal s 0=xs.length
  pointer : regVal s 1=cur
  logs : regVal s 2=logBase
  massReg : regVal s 3=m
  dotReg : regVal s 4=d
  one : regVal s 10=1

/-- Loop invariant with a pair of nonnegative prefix accumulators.
Memory fit includes the one-past-last pointer, even for an empty list. -/
theorem loop_runs {w n L cap : ℕ} (s : State w) (cur logBase m d : ℕ)
    (xs : List (ℕ × ℕ)) (hr : Ready cur logBase m d xs s)
    (hf : FlatMem s cur xs) (hl : LogMem (n:=n) (L:=L) (cap:=cap) s logBase (xs.map Prod.snd))
    (hcur : cur+2*xs.length<2^w)
    (haddr : ∀ p∈xs,logBase+p.2<2^w)
    (hlog : ∀ p∈xs,tableLookup n L cap p.2<2^w)
    (hm : m+mass xs<2^w) (hd : d+dot (tableLookup n L cap) xs<2^w) :
    ∃ t,Runs code s t (24*xs.length+1) ∧
      Ready (cur+2*xs.length) logBase (m+mass xs) (d+dot (tableLookup n L cap) xs) [] t ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  induction xs generalizing s cur m d with
  | nil =>
    refine ⟨s,?_,?_,rfl,rfl⟩
    · exact Runs.done hr.remaining
    · simpa [mass,dot] using hr
  | cons p ps ih =>
    have hgo : (s.get 0).val≠0 := by change regVal s 0≠0; rw [hr.remaining]; simp
    have hmem := flat_head s cur p ps hf
    have hp : p ∈ p::ps := List.mem_cons_self
    have hlogmem := hl p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have hm' : m+p.1+mass ps<2^w := by simpa [Nat.add_assoc] using hm
    have hd' : d+p.1*tableLookup n L cap p.2+dot (tableLookup n L cap) ps<2^w := by
      simpa [Nat.add_assoc] using hd
    obtain ⟨u,k,hu,hum,hud,hup,hur,hul,huone,hmem',hbits',hk⟩ :=
      body_step (n:=n) (L:=L) (cap:=cap) s cur logBase m d p ps
        hr.remaining hr.pointer hr.logs hr.massReg hr.dotReg hr.one
        (by simp at hcur; omega) (by simp at hcur; omega) (by simp at hcur; omega)
        (haddr p hp) (by omega) (hlog p hp) hmem.1 hmem.2 hlogmem
        (by omega) (by omega) (by omega)
    have hready : Ready (cur+2) logBase (m+p.1) (d+p.1*tableLookup n L cap p.2) ps u :=
      ⟨hur,hup,hul,hum,hud,huone⟩
    have hflat : FlatMem u (cur+2) ps := by
      intro i hi
      rw [hmem']
      exact flat_tail s cur p ps hf i hi
    have hlogs : LogMem (n:=n) (L:=L) (cap:=cap) u logBase (ps.map Prod.snd) := by
      intro j hj
      rw [hmem']
      exact hl j (by simp [hj])
    obtain ⟨t,ht,htr,htm,htb⟩ := ih u (cur+2) (m+p.1) (d+p.1*tableLookup n L cap p.2)
      hready hflat hlogs (by simp at hcur; omega)
      (fun q hq => haddr q (List.mem_cons_of_mem _ hq))
      (fun q hq => hlog q (List.mem_cons_of_mem _ hq)) hm' hd'
    refine ⟨t,?_,?_,htm.trans hmem',htb.trans hbits'⟩
    · have hc : k=23 := by rw [hk,step_length]
      rw [hc] at hu
      have hrun := Runs.more hgo hu ht
      simpa [code,List.length_cons,show ∀ a : ℕ,1+23+(24*a+1)=24*(a+1)+1 by omega] using hrun
    · simpa [List.length_cons,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htr

/-- Actual score width proves the two natural total bounds, without
needing an extra fit hypothesis for every loop prefix. -/
theorem total_fits {n L cap h : ℕ} {xs : List (ℕ × ℕ)}
    (hf : RAMScoreFits n L cap h xs) :
    mass xs<2^width n L ∧ dot (tableLookup n L cap) xs<2^width n L := by
  obtain ⟨hm,hd,_,_⟩ := hf xs.length
  rw [List.take_length] at hm hd
  rw [accumulate_eq] at hm hd
  change mass xs<2^width n L at hm
  change |(dot (tableLookup n L cap) xs:ℤ)|<(2^width n L:ℕ) at hd
  refine ⟨hm,?_⟩
  rw [abs_of_nonneg (Int.natCast_nonneg _ : (0:ℤ)≤(dot (tableLookup n L cap) xs:ℤ))] at hd
  exact_mod_cast hd

/-- Complete actual sparse fold at the chosen input-sized word width.
The memory region hypotheses are explicit; no log table is recomputed
during the scan. -/
theorem actual_loop {n L cap h : ℕ} (s : State (width n L)) (cur logBase : ℕ)
    (xs : List (ℕ × ℕ)) (hn : 1≤n) (hL : 2≤L) (hc : cap≤n+L)
    (hr : Ready cur logBase 0 0 xs s)
    (hf : FlatMem s cur xs) (hl : LogMem (n:=n) (L:=L) (cap:=cap) s logBase (xs.map Prod.snd))
    (hcur : cur+2*xs.length<2^width n L)
    (haddr : ∀ p∈xs,logBase+p.2<2^width n L)
    (hfit : RAMScoreFits n L cap h xs) :
    ∃ t,Runs code s t (24*xs.length+1) ∧
      regVal t 3=(accumulate (tableLookup n L cap) xs).1 ∧
      (regVal t 4:ℤ)=(accumulate (tableLookup n L cap) xs).2 ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨hm,hd⟩ := total_fits hfit
  obtain ⟨t,ht,htr,htm,htb⟩ := loop_runs (n:=n) (L:=L) (cap:=cap) s cur logBase 0 0 xs
    hr hf hl hcur haddr (fun p _ => widen (k:=7) (by decide)
      (CleanCounterWidth.lookup_fit n L cap p.2 hn hL hc)) (by simpa) (by simpa)
  refine ⟨t,ht,?_,?_,htm,htb⟩
  · rw [accumulate_eq]; simpa using htr.massReg
  · rw [accumulate_eq]; simp [htr.dotReg]

#print axioms loop_runs
#print axioms actual_loop
end AssemblyP1.CleanRAMSparseLoop
