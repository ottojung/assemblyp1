import AssemblyP1.CleanRAMFlattenPayload

/-! The exact enqueue writes affect only the current child field,
the next FIFO slot, and its two raw header words. The packed source
trie and all earlier records are framed. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFlattenLayout
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMPlacement
open CleanFixedTrie CleanTrieFlatten CleanRAMTrieLookup CleanRAMTrieLink
open CleanRAMFlattenChild
abbrev Mem (w : ℕ) := Word w → Word w

structure Layout (w : ℕ) where
  lo : ℕ
  hi : ℕ
  queue : ℕ
  raw : ℕ
  term : ℕ
  cap : ℕ
  srcOrder : lo≤hi
  queueOrder : hi≤queue
  rawOrder : queue+cap≤raw
  termOrder : raw+6*cap≤term
  fits : term+4*cap<2^w

def SourceAt {w : ℕ} (s : State w) (m : Mem w) (l : Layout w) : Prop :=
  ∀ x : Word w,l.lo≤x.val → x.val<l.hi → s.mem x=m x

structure SourceJob {w : ℕ} (m : Mem w) (l : Layout w) (p : ℕ) (j : Job Entry) : Prop where
  tree : TreeAt m p j.tree
  nonnull : p≠0
  region : ∀ x∈Nodes m p j.tree,l.lo≤x ∧ x+8≤l.hi

def JobAt {w : ℕ} (s : State w) (m : Mem w) (l : Layout w) (idx : ℕ) (j : Job Entry) : Prop :=
  ∃ p,SourceJob m l p j ∧
    s.mem (encode w (l.queue+idx))=encode w p ∧
    s.mem (encode w (l.raw+6*idx))=encode w j.parent ∧
    s.mem (encode w (l.raw+6*idx+1))=encode w j.last.val

def JobsAt {w : ℕ} (s : State w) (m : Mem w) (l : Layout w) (i : ℕ) (js : List (Job Entry)) : Prop :=
  ∀ k : Fin js.length,JobAt s m l (i+k.val) js[k]

def GlobalFrame {w : ℕ} (s t : State w) (l : Layout w) : Prop :=
  ∀ x : Word w,x.val<l.queue ∨ l.term+4*l.cap≤x.val → t.mem x=s.mem x

theorem source_job_region {w : ℕ} {m : Mem w} {l : Layout w} {p : ℕ} {j : Job Entry}
    (h : SourceJob m l p j) : l.lo≤p ∧ p+8≤l.hi := by
  have hp : p∈Nodes m p j.tree := CleanRAMTrieLink.mem_p_of_subset h.nonnull h.tree (by intro x hx; exact hx)
  exact h.region p hp

theorem source_child {w : ℕ} {m : Mem w} {l : Layout w} {p : ℕ} {j : Job Entry}
    (h : SourceJob m l p j) (i : ℕ) (a : Fin 4)
    (hn : cell m (p+a.val)≠0) :
    SourceJob m l (cell m (p+a.val)) ⟨child j.tree a,i,a⟩ := by
  exact ⟨child_at m p j.tree h.tree h.nonnull a,hn,
    fun x hx=>h.region x (child_nodes_subset m p j.tree a hx)⟩

theorem source_child_empty {w : ℕ} {m : Mem w} {l : Layout w} {p : ℕ} {j : Job Entry}
    (h : SourceJob m l p j) (a : Fin 4) :
    cell m (p+a.val)=0 ↔ nodeCount (child j.tree a)=0 := by
  have ht := child_at m p j.tree h.tree h.nonnull a
  cases he : child j.tree a with
  | empty => rw [he] at ht; simp [nodeCount]; exact ht
  | node v aa cc gg tt =>
    have hh : cell m (p+a.val)≠0 := by rw [he] at ht; exact ht.1
    simp [nodeCount,hh]

theorem source_cell {w : ℕ} {s : State w} {m : Mem w} {l : Layout w} {p : ℕ} {j : Job Entry}
    (h : SourceAt s m l) (hj : SourceJob m l p j) (a : Fin 4) :
    cell s.mem (p+a.val)=cell m (p+a.val) := by
  have hr := source_job_region hj
  have ha := a.isLt
  have hf := nonnull_node m p j.tree hj.tree hj.nonnull
  unfold cell
  rw [h _ (by rw [encode_exact _ _ (by omega)]; omega)
    (by rw [encode_exact _ _ (by omega)]; omega)]

theorem source_terminal {w : ℕ} {s : State w} {m : Mem w} {l : Layout w} {p : ℕ} {j : Job Entry}
    (h : SourceAt s m l) (hj : SourceJob m l p j) :
    TerminalAt s.mem p (value j.tree) := by
  have ht := terminal_at m p j.tree hj.tree hj.nonnull
  have hr := source_job_region hj
  have hp := nonnull_node m p j.tree hj.tree hj.nonnull
  have he (i : ℕ) (hi : i<8) : cell s.mem (p+i)=cell m (p+i) := by
    unfold cell
    rw [h _ (by rw [encode_exact _ _ (by omega)]; omega)
      (by rw [encode_exact _ _ (by omega)]; omega)]
  cases hv : value j.tree with
  | none => rw [hv] at ht; exact (he 4 (by decide)).trans ht
  | some e =>
    rw [hv] at ht
    exact ⟨(he 4 (by decide)).trans ht.1,(he 5 (by decide)).trans ht.2.1,
      (he 6 (by decide)).trans ht.2.2.1,(he 7 (by decide)).trans ht.2.2.2⟩

theorem mem_other {w : ℕ} (m : Mem w) (l : Layout w) (i next c : ℕ) (a : Fin 4)
    (hi : i<next) (hn : next<l.cap) (x : Word w)
    (h1 : x.val≠l.queue+next) (h2 : x.val≠l.raw+6*next)
    (h3 : x.val≠l.raw+6*next+1) (h4 : x.val≠l.raw+6*i+2+a.val) :
    outputMemory m l.queue l.raw i next c a x=m x := by
  have hraw := l.termOrder
  have hq := l.rawOrder
  have hw := l.fits
  have ha := a.isLt
  have ne (v : ℕ) (hv : v<2^w) (hne : x.val≠v) : x≠encode w v := by
    intro he
    have hh := congrArg Fin.val he
    rw [encode_exact _ _ hv] at hh
    exact hne hh
  have n1 := ne _ (by omega) h1
  have n2 := ne _ (by omega) h2
  have n3 := ne _ (by omega) h3
  have n4 := ne _ (by omega) h4
  unfold outputMemory
  split <;> simp [Function.update_of_ne,n1,n2,n3,n4]

theorem field_written {w : ℕ} (m : Mem w) (l : Layout w) (i next c : ℕ) (a : Fin 4) :
    outputMemory m l.queue l.raw i next c a (encode w (l.raw+6*i+2+a.val))=
      encode w (if c=0 then 0 else next+1) := by
  by_cases hz : c=0 <;> simp [outputMemory,hz]

theorem new_job {w : ℕ} (s t : State w) (m : Mem w) (l : Layout w)
    (i next p : ℕ) (a : Fin 4) (j : Job Entry)
    (hi : i<next) (hn : next<l.cap)
    (hj : SourceJob m l p j) (hc : cell m (p+a.val)≠0)
    (hm : t.mem=outputMemory s.mem l.queue l.raw i next (cell m (p+a.val)) a) :
    JobAt t m l next ⟨child j.tree a,i,a⟩ := by
  have hraw := l.termOrder
  have hq := l.rawOrder
  have hw := l.fits
  have ha := a.isLt
  have ne (x y : ℕ) (hx : x<2^w) (hy : y<2^w) (hne : x≠y) :
      encode w x≠encode w y := by
    intro he
    have hh := congrArg Fin.val he
    rw [encode_exact _ _ hx,encode_exact _ _ hy] at hh
    exact hne hh
  refine ⟨cell m (p+a.val),source_child hj i a hc,?_,?_,?_⟩
  · rw [hm]
    simp [outputMemory,hc,Function.update_of_ne,
      ne _ _ (by omega) (by omega) (by omega : l.queue+next≠l.raw+6*i+2+a.val),
      ne _ _ (by omega) (by omega) (by omega : l.queue+next≠l.raw+6*next+1),
      ne _ _ (by omega) (by omega) (by omega : l.queue+next≠l.raw+6*next)]
  · rw [hm]
    simp [outputMemory,hc,Function.update_of_ne,
      ne _ _ (by omega) (by omega) (by omega : l.raw+6*next≠l.raw+6*i+2+a.val),
      ne _ _ (by omega) (by omega) (by omega : l.raw+6*next≠l.raw+6*next+1)]
  · rw [hm]
    simp [outputMemory,hc,Function.update_of_ne,
      ne _ _ (by omega) (by omega) (by omega : l.raw+6*next+1≠l.raw+6*i+2+a.val)]

theorem old_job {w : ℕ} {s t : State w} {m : Mem w} {l : Layout w}
    {i next c k : ℕ} {a : Fin 4} {j : Job Entry}
    (hi : i<next) (hn : next<l.cap) (hk : k<next)
    (hj : JobAt s m l k j)
    (hm : t.mem=outputMemory s.mem l.queue l.raw i next c a) :
    JobAt t m l k j := by
  have hraw := l.termOrder
  have hq := l.rawOrder
  have hw := l.fits
  have ha := a.isLt
  obtain ⟨p,hp,hqp,hh,hl⟩ := hj
  refine ⟨p,hp,?_,?_,?_⟩
  · rw [hm,mem_other s.mem l i next c a hi hn _] <;> try exact hqp
    all_goals rw [encode_exact _ _ (by omega)]; omega
  · rw [hm,mem_other s.mem l i next c a hi hn _] <;> try exact hh
    all_goals rw [encode_exact _ _ (by omega)]; omega
  · rw [hm,mem_other s.mem l i next c a hi hn _] <;> try exact hl
    all_goals rw [encode_exact _ _ (by omega)]; omega

theorem old_source {w : ℕ} {s t : State w} {m : Mem w} {l : Layout w}
    {i next c : ℕ} {a : Fin 4} (hi : i<next) (hn : next<l.cap)
    (hs : SourceAt s m l)
    (hm : t.mem=outputMemory s.mem l.queue l.raw i next c a) :
    SourceAt t m l := by
  intro x hx hy
  have hq := l.queueOrder
  have hr := l.rawOrder
  rw [hm,mem_other s.mem l i next c a hi hn _ (by omega) (by omega) (by omega) (by omega)]
  exact hs x hx hy

theorem child_global_frame {w : ℕ} {s t : State w} {l : Layout w}
    {i next c : ℕ} {a : Fin 4} (hi : i<next) (hn : next<l.cap)
    (hm : t.mem=outputMemory s.mem l.queue l.raw i next c a) :
    GlobalFrame s t l := by
  intro x hx
  have hraw := l.termOrder
  have hq := l.rawOrder
  have ha := a.isLt
  rw [hm,mem_other s.mem l i next c a hi hn _ (by omega) (by omega) (by omega) (by omega)]

#print axioms old_job
#print axioms new_job
#print axioms child_global_frame
end AssemblyP1.CleanRAMFlattenLayout

