import AssemblyP1.SingletonBESTDegree
import AssemblyP1.SpectrumBESTWeights

/-!
# At most one out-branching vertex on a simple heavy cycle

This formalizes the structural lemma of `heavy-cycle-runs-506.md` §2 using
the verified BEST tree-weight formula (`SpectrumBEST.bestWeight`) and the
local degree restrictions of `SingletonBESTDegree`.

The argument is the weighted in-arborescence substitution.  At a vertex of a
type graph, write `d v` for the total outgoing multiplicity.  The BEST
identity at normalized weight one is

`treeCount c r * ∏ v (d v - 1)! = ∏ e (c e)!`.

Because a vertex has at most two positive outgoing types
(`not_three_out_of_bestWeight_one`) and at most one heavy outgoing type
(`heavy_out_unique_of_bestWeight_one`), the local factorial ratio is `1` at a
branching vertex and `d v` at a nonbranching one.  Hence

`treeCount c r = ∏ v localDegree c v`.

Given a simple cycle all of whose edge types are heavy, root a type
arborescence at a branching cycle vertex: cycle vertices follow the heavy
successor, outside vertices follow a shortest-path edge towards the cycle.
At every nonbranching vertex the selected multiplicity cancels `d v`; a
second branching vertex on the cycle contributes a further factor at least
two.  Therefore the tree weight would be at least `2 * treeCount`, which is
impossible.

`HeavyCycle` is a simple directed cycle in the read-type graph.  `OutsideTree`
is the distance-decreasing part of the arborescence: it is the only graph
reachability input, and `outsideTreeOfReach` constructs it from directed
reachability to the cycle.
-/

namespace AssemblyP1.HeavyCycleBranching

open Finset BESTCyclic BESTCount BESTLastExit LabelledEulerTour SpectrumBESTWeights
open scoped Classical BigOperators

variable {α : Type} [Fintype α] [DecidableEq α] {L : ℕ}

/-! ## Local degree vocabulary -/

/-- A vertex is out-branching when two distinct positive outgoing read
types leave it. -/
def Branching (c : (Fin L → α) → ℕ) (v : Fin (L-1) → α) : Prop :=
  ∃ a b : Fin L → α,
    OrientedRigidity.winPrefix a = v ∧ OrientedRigidity.winPrefix b = v ∧
      a ≠ b ∧ 0 < c a ∧ 0 < c b

/-- Normalized BEST weight one at every vertex of positive outgoing degree. -/
def BestOne (c : (Fin L → α) → ℕ) : Prop :=
  ∀ v : Fin (L-1) → α, 0 < SpectrumBEST.capacityDegree c v →
    SpectrumBEST.bestWeight c v = 1

/-- At most two distinct positive outgoing types at every vertex. -/
def AtMostTwoOut (c : (Fin L → α) → ℕ) : Prop :=
  ∀ (v : Fin (L-1) → α) (a b d : Fin L → α),
    OrientedRigidity.winPrefix a = v → OrientedRigidity.winPrefix b = v →
    OrientedRigidity.winPrefix d = v →
    a ≠ b → a ≠ d → b ≠ d → 0 < c a → 0 < c b → 0 < c d → False

/-- At most one heavy outgoing type at every vertex. -/
def HeavyOutUnique (c : (Fin L → α) → ℕ) : Prop :=
  ∀ (v : Fin (L-1) → α) (a b : Fin L → α),
    OrientedRigidity.winPrefix a = v → OrientedRigidity.winPrefix b = v →
    2 ≤ c a → 2 ≤ c b → a = b

theorem degree_pos_of_pos {c : (Fin L → α) → ℕ} {v : Fin (L-1) → α}
    {e : Fin L → α} (he : OrientedRigidity.winPrefix e = v) (hc : 0 < c e) :
    0 < SpectrumBEST.capacityDegree c v := by
  unfold SpectrumBEST.capacityDegree
  rw [← he]
  exact lt_of_lt_of_le hc (single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_filter.mpr ⟨mem_univ e, rfl⟩))

/-- The two local restrictions are consequences of normalized BEST weight
one, via the checked `SingletonBESTDegree` lemmas. -/
theorem atMostTwoOut_of_bestOne (c : (Fin L → α) → ℕ) (h : BestOne c) :
    AtMostTwoOut c := by
  intro v a b d ha hb hd hab had hbd hca hcb hcd
  exact SingletonBESTDegree.not_three_out_of_bestWeight_one c v
    (h v (degree_pos_of_pos ha hca)) a b d ha hb hd hab had hbd hca hcb hcd

theorem heavyOutUnique_of_bestOne (c : (Fin L → α) → ℕ) (h : BestOne c) :
    HeavyOutUnique c := by
  intro v a b ha hb hca hcb
  exact SingletonBESTDegree.heavy_out_unique_of_bestWeight_one c v
    (h v (degree_pos_of_pos ha (by omega))) a b ha hb hca hcb

/-! ## The local factorial identity -/

/-- The local factor left after cancelling the arborescence choice: one at a
branching vertex (its outgoing counts are `a,1`), the total degree at a
nonbranching vertex, and one at an isolated vertex. -/
noncomputable def localDegree (c : (Fin L → α) → ℕ) (v : Fin (L-1) → α) : ℕ :=
  if Branching c v then 1 else max 1 (SpectrumBEST.capacityDegree c v)

theorem localDegree_of_branching {c : (Fin L → α) → ℕ} {v : Fin (L-1) → α}
    (h : Branching c v) : localDegree c v = 1 := by
  simp [localDegree, h]

theorem localDegree_of_not_branching {c : (Fin L → α) → ℕ} {v : Fin (L-1) → α}
    (h : ¬ Branching c v) (hd : 0 < SpectrumBEST.capacityDegree c v) :
    localDegree c v = SpectrumBEST.capacityDegree c v := by
  simp [localDegree, h, Nat.max_eq_right hd]

private theorem sum_filter_support {E : Type*} [DecidableEq E] (s : Finset E)
    (c : E → ℕ) :
    ∑ w ∈ s, c w = ∑ w ∈ s.filter (fun w => c w ≠ 0), c w := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun w => c w ≠ 0)]
  have hzero : ∑ w ∈ s.filter (fun w => ¬ c w ≠ 0), c w = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    simp only [mem_filter, not_not] at hw
    exact hw.2
  rw [hzero, add_zero]

private theorem prod_filter_support {E : Type*} [DecidableEq E] (s : Finset E)
    (c : E → ℕ) :
    ∏ w ∈ s, (c w).factorial =
      ∏ w ∈ s.filter (fun w => c w ≠ 0), (c w).factorial := by
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun w => c w ≠ 0)]
  have hone : ∏ w ∈ s.filter (fun w => ¬ c w ≠ 0), (c w).factorial = 1 := by
    apply Finset.prod_eq_one
    intro w hw
    simp only [mem_filter, not_not] at hw
    rw [hw.2, Nat.factorial_zero]
  rw [hone, mul_one]

/-- Positive outgoing types form a set of size at most two, and at most one
of them is heavy; hence the local factorial ratio is exactly `localDegree`
times `(d-1)!`. -/
theorem localDegree_mul_factorial (c : (Fin L → α) → ℕ)
    (h2 : AtMostTwoOut c) (hh : HeavyOutUnique c) (v : Fin (L-1) → α) :
    localDegree c v * (SpectrumBEST.capacityDegree c v - 1).factorial =
      ∏ w ∈ univ.filter (fun w => OrientedRigidity.winPrefix w = v),
        (c w).factorial := by
  classical
  let s := univ.filter (fun w : Fin L → α => OrientedRigidity.winPrefix w = v)
  have hmem (w : Fin L → α) : w ∈ s ↔ OrientedRigidity.winPrefix w = v := by
    simp [s]
  by_cases hd : SpectrumBEST.capacityDegree c v = 0
  · have hzero : ∀ w ∈ s, c w = 0 := by
      intro w hw
      by_contra hc
      have hpos : 0 < SpectrumBEST.capacityDegree c v :=
        degree_pos_of_pos ((hmem w).mp hw) (Nat.pos_of_ne_zero hc)
      omega
    have hprod : (∏ w ∈ s, (c w).factorial) = 1 :=
      Finset.prod_eq_one (fun w hw => by rw [hzero w hw]; rfl)
    rw [hprod]
    have hnb : ¬ Branching c v := by
      rintro ⟨a, b, ha, hb, hab, hca, _⟩
      have hca0 : c a = 0 := hzero a ((hmem a).mpr ha)
      omega
    simp [localDegree, hnb, hd]
  · have hdpos : 0 < SpectrumBEST.capacityDegree c v := Nat.pos_of_ne_zero hd
    by_cases hbr : Branching c v
    · obtain ⟨a, b, ha, hb, hab, hca, hcb⟩ := hbr
      have hsingle : c a = 1 ∨ c b = 1 := by
        by_contra h
        push Not at h
        have h2a : 2 ≤ c a := by omega
        have h2b : 2 ≤ c b := by omega
        exact hab (hh v a b ha hb h2a h2b)
      have hcover : ∀ w ∈ s, c w ≠ 0 → w = a ∨ w = b := by
        intro w hw hw0
        by_contra h
        push Not at h
        exact h2 v a b w ha hb ((hmem w).mp hw) hab h.1.symm h.2.symm hca hcb
          (Nat.pos_of_ne_zero hw0)
      have ht : s.filter (fun w => c w ≠ 0) = {a, b} := by
        apply Finset.Subset.antisymm
        · intro x hx
          simp only [mem_filter] at hx
          rcases hcover x hx.1 hx.2 with h | h <;> simp [h]
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_filter.mpr ⟨(hmem _).mpr ha, hca.ne'⟩
          · exact mem_filter.mpr ⟨(hmem _).mpr hb, hcb.ne'⟩
      have hsum : SpectrumBEST.capacityDegree c v = c a + c b := by
        unfold SpectrumBEST.capacityDegree
        change (∑ w ∈ s, c w) = c a + c b
        rw [sum_filter_support, ht, Finset.sum_pair hab]
      have hprod : (∏ w ∈ s, (c w).factorial) =
          (c a).factorial * (c b).factorial := by
        rw [prod_filter_support, ht, Finset.prod_pair hab]
      have hfac : (c a).factorial * (c b).factorial =
          (c a + c b - 1).factorial := by
        rcases hsingle with h1 | h1
        · rw [h1, Nat.factorial_one, one_mul]
          exact congrArg Nat.factorial (by omega)
        · rw [h1, Nat.factorial_one, mul_one]
          exact congrArg Nat.factorial (by omega)
      have hbr' : Branching c v := ⟨a, b, ha, hb, hab, hca, hcb⟩
      rw [hprod, hsum, localDegree_of_branching hbr', one_mul, hfac]
    · -- nonbranching: a single positive outgoing type, of multiplicity `d`
      have hex : ∃ w ∈ s, 0 < c w := by
        by_contra h
        push Not at h
        have hzero : ∑ w ∈ s, c w = 0 :=
          Finset.sum_eq_zero (fun w hw => by have := h w hw; omega)
        have : SpectrumBEST.capacityDegree c v = 0 := by
          unfold SpectrumBEST.capacityDegree
          exact hzero
        omega
      obtain ⟨a, ha, ha0⟩ := hex
      have huniq : ∀ w ∈ s, c w ≠ 0 → w = a := by
        intro w hw hw0
        by_contra hne
        exact hbr ⟨a, w, (hmem a).mp ha, (hmem w).mp hw,
          fun h => hne h.symm, ha0, Nat.pos_of_ne_zero hw0⟩
      have ht : s.filter (fun w => c w ≠ 0) = {a} := by
        apply Finset.Subset.antisymm
        · intro x hx
          simp only [mem_filter] at hx
          simp [huniq x hx.1 hx.2]
        · intro x hx
          simp only [mem_singleton] at hx
          subst x
          exact mem_filter.mpr ⟨ha, ha0.ne'⟩
      have hsum : SpectrumBEST.capacityDegree c v = c a := by
        unfold SpectrumBEST.capacityDegree
        change (∑ w ∈ s, c w) = c a
        rw [sum_filter_support, ht, Finset.sum_singleton]
      have hprod : (∏ w ∈ s, (c w).factorial) = (c a).factorial := by
        rw [prod_filter_support, ht, Finset.prod_singleton]
      rw [hprod, localDegree_of_not_branching hbr hdpos, hsum]
      exact Nat.mul_factorial_pred (by omega)

/-! ## Simple heavy cycles and their cyclic rank

The cycle is indexed by `Fin p` with `p > 0`; the successor of `i` is `i + 1`
in the cyclic additive group `Fin p`.  `cycleRank` is the number of successor
steps from `i` to the chosen root, so it strictly decreases along the cycle
except at the root. -/

section Cycle

open Fin.NatCast

variable {c : (Fin L → α) → ℕ} {p : ℕ} [NeZero p]

theorem finNext_iterate (i : Fin p) (n : ℕ) :
    ((· + 1 : Fin p → Fin p)^[n]) i = i + (n : Fin p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    push_cast
    abel

theorem finNext_reaches_val (i j : Fin p) :
    ((· + 1 : Fin p → Fin p)^[(j - i).val]) i = j := by
  rw [finNext_iterate]
  have h : ((j - i).val : Fin p) = j - i := by
    apply Fin.ext
    simp
  rw [h]
  exact add_sub_cancel i j

theorem finNext_reaches (i j : Fin p) :
    ∃ n, ((· + 1 : Fin p → Fin p)^[n]) i = j :=
  ⟨(j - i).val, finNext_reaches_val i j⟩

/-- A simple directed cycle in the read-type graph, all of whose edge types
are heavy.  `vert` is injective, so the vertices are distinct. -/
structure HeavyCycle (c : (Fin L → α) → ℕ) (p : ℕ) [NeZero p] where
  vert : Fin p → Fin (L-1) → α
  edge : Fin p → Fin L → α
  vert_inj : Function.Injective vert
  tail_edge : ∀ i, OrientedRigidity.winPrefix (edge i) = vert i
  head_edge : ∀ i, OrientedRigidity.winSuffix (edge i) = vert (i + 1)
  heavy : ∀ i, 2 ≤ c (edge i)

/-- Number of successor steps from `i` to `root` on the cyclic index set. -/
noncomputable def cycleRank (root : Fin p) (i : Fin p) : ℕ :=
  Nat.find (finNext_reaches i root)

theorem cycleRank_spec (root i : Fin p) :
    ((· + 1 : Fin p → Fin p)^[cycleRank root i]) i = root :=
  Nat.find_spec (finNext_reaches i root)

theorem cycleRank_le (root i : Fin p) {n : ℕ}
    (h : ((· + 1 : Fin p → Fin p)^[n]) i = root) : cycleRank root i ≤ n :=
  Nat.find_min' (finNext_reaches i root) h

theorem cycleRank_root (root : Fin p) :
    cycleRank root root = 0 :=
  Nat.le_zero.mp (cycleRank_le root root (by simp))

theorem cycleRank_pos {root i : Fin p} (h : i ≠ root) :
    0 < cycleRank root i := by
  rcases Nat.eq_zero_or_pos (cycleRank root i) with h0 | hpos
  · exfalso
    apply h
    have hs := cycleRank_spec root i
    rw [h0] at hs
    simpa using hs
  · exact hpos

theorem cycleRank_lt_period (root i : Fin p) :
    cycleRank root i < p :=
  lt_of_le_of_lt (cycleRank_le root i (finNext_reaches_val i root)) (root - i).isLt

theorem cycleRank_next_lt {root i : Fin p} (h : i ≠ root) :
    cycleRank root (i + 1) < cycleRank root i := by
  have hpos := cycleRank_pos h
  obtain ⟨k, hk⟩ : ∃ k, cycleRank root i = k + 1 := ⟨cycleRank root i - 1, by omega⟩
  have h1 : ((· + 1 : Fin p → Fin p)^[k]) (i + 1) = i + ((k + 1 : ℕ) : Fin p) := by
    rw [finNext_iterate]
    push_cast
    abel
  have h2 : i + ((k + 1 : ℕ) : Fin p) = root := by
    rw [← hk, ← finNext_iterate]
    exact cycleRank_spec root i
  have := cycleRank_le root (i + 1) (h1.trans h2)
  omega

end Cycle

/-! ## Distance to a cycle and the outside arborescence -/

section Outside

open Fin.NatCast

variable {c : (Fin L → α) → ℕ} {p : ℕ} [NeZero p]

/-- Directed paths of positive read types. -/
inductive EdgePath (c : (Fin L → α) → ℕ) : (Fin (L-1) → α) → (Fin (L-1) → α) → Type
  | nil (v : Fin (L-1) → α) : EdgePath c v v
  | cons {v w u : Fin (L-1) → α} (e : Fin L → α)
      (ht : OrientedRigidity.winPrefix e = v) (hw : OrientedRigidity.winSuffix e = w)
      (hc : 0 < c e) (q : EdgePath c w u) : EdgePath c v u

namespace EdgePath

/-- Number of edges of a positive path. -/
def length : {v u : Fin (L-1) → α} → EdgePath c v u → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ _ q => q.length + 1

/-- The first edge of a nonempty path. -/
def first : {v u : Fin (L-1) → α} → (q : EdgePath c v u) → q.length ≠ 0 →
    {e : Fin L → α // OrientedRigidity.winPrefix e = v ∧ 0 < c e}
  | _, _, .cons e ht _ hc _, _ => ⟨e, ht, hc⟩
  | _, _, .nil _, h => absurd rfl h

/-- Append one edge at the end of a path. -/
def snoc : {v w : (Fin (L-1) → α)} → EdgePath c v w → {u : (Fin (L-1) → α)} →
    (e : Fin L → α) → OrientedRigidity.winPrefix e = w →
      OrientedRigidity.winSuffix e = u → 0 < c e → EdgePath c v u
  | _, _, .nil _, _, e, hpe, hhe, hce => .cons e hpe hhe hce (.nil _)
  | _, _, .cons e' ht hw hc' q, _, e, hpe, hhe, hce =>
      .cons e' ht hw hc' (q.snoc e hpe hhe hce)

end EdgePath

/-- A vertex lies on the cycle. -/
def OnCycle (C : HeavyCycle c p) (v : Fin (L-1) → α) : Prop :=
  ∃ i, C.vert i = v

/-- Reachability to the cycle by positive edges. -/
def ReachesCycle (C : HeavyCycle c p) : Prop :=
  ∀ v, 0 < SpectrumBEST.capacityDegree c v →
    ∃ w, OnCycle C w ∧ Nonempty (EdgePath c v w)

omit [Fintype α] [DecidableEq α] in
theorem exists_length (C : HeavyCycle c p) {v : Fin (L-1) → α}
    (h : ∃ w, OnCycle C w ∧ Nonempty (EdgePath c v w)) :
    ∃ n, ∃ w, OnCycle C w ∧ ∃ q : EdgePath c v w, q.length = n := by
  obtain ⟨w, hw, ⟨q⟩⟩ := h
  exact ⟨q.length, w, hw, q, rfl⟩

/-- Shortest positive-path length from `v` to the cycle, when one exists. -/
noncomputable def distToCycle (C : HeavyCycle c p) (_hreach : ReachesCycle (c:=c) C)
    (v : Fin (L-1) → α) : ℕ :=
  if h : ∃ w, OnCycle C w ∧ Nonempty (EdgePath c v w) then
    Nat.find (exists_length C h)
  else 0

theorem distToCycle_spec (C : HeavyCycle c p) (hreach : ReachesCycle (c:=c) C)
    (v : Fin (L-1) → α) (h : ∃ w, OnCycle C w ∧ Nonempty (EdgePath c v w)) :
    ∃ w, OnCycle C w ∧ ∃ q : EdgePath c v w, q.length = distToCycle C hreach v := by
  unfold distToCycle
  rw [dite_eq_left h]
  exact Nat.find_spec (exists_length C h)

theorem distToCycle_le (C : HeavyCycle c p) (hreach : ReachesCycle (c:=c) C)
    (v : Fin (L-1) → α) {n : ℕ}
    (h : ∃ w, OnCycle C w ∧ ∃ q : EdgePath c v w, q.length = n) :
    distToCycle C hreach v ≤ n := by
  obtain ⟨w, hw, q, hq⟩ := h
  unfold distToCycle
  rw [dite_eq_left ⟨w, hw, ⟨q⟩⟩]
  exact Nat.find_min' _ ⟨w, hw, q, hq⟩

/-- A shortest path to the cycle starts with an edge that strictly decreases
the distance. -/
theorem exists_decreasing_edge (C : HeavyCycle c p) (hreach : ReachesCycle (c:=c) C)
    {v : Fin (L-1) → α} (hv : ¬ OnCycle C v)
    (hd : 0 < SpectrumBEST.capacityDegree c v) :
    ∃ e : Fin L → α, OrientedRigidity.winPrefix e = v ∧ 0 < c e ∧
      distToCycle C hreach (OrientedRigidity.winSuffix e) < distToCycle C hreach v := by
  obtain ⟨w, hw, q, hq⟩ := distToCycle_spec C hreach v (hreach v hd)
  cases q with
  | nil => exact absurd hw hv
  | cons e ht hw' hc q' =>
    subst hw'
    refine ⟨e, ht, hc, ?_⟩
    have hle : distToCycle C hreach (OrientedRigidity.winSuffix e) ≤ q'.length :=
      distToCycle_le C hreach _ ⟨w, hw, q', rfl⟩
    have hlen : q'.length + 1 = distToCycle C hreach v := hq
    omega

omit [Fintype α] [DecidableEq α] in
theorem not_onCycle_iff (C : HeavyCycle c p) (v : Fin (L-1) → α) :
    ¬ OnCycle C v ↔ ∀ i, v ≠ C.vert i := by
  constructor
  · rintro h i hi
    exact h ⟨i, hi.symm⟩
  · rintro h ⟨i, hi⟩
    exact h i hi.symm

/-- Distance-decreasing data outside the cycle: the sole reachability input
of the arborescence construction. -/
structure OutsideTree (C : HeavyCycle c p) where
  rank : (Fin (L-1) → α) → ℕ
  rank_ge : ∀ v, (∀ i, v ≠ C.vert i) → p ≤ rank v
  choice : ∀ (v : Fin (L-1) → α), (∀ i, v ≠ C.vert i) →
    0 < SpectrumBEST.capacityDegree c v → {w : Fin L → α // OrientedRigidity.winPrefix w = v ∧ 0 < c w}
  rank_lt : ∀ (v : Fin (L-1) → α) (hv : ∀ i, v ≠ C.vert i)
    (hd : 0 < SpectrumBEST.capacityDegree c v),
    rank (OrientedRigidity.winSuffix (choice v hv hd).val) < rank v

/-- The chosen first edge of a shortest path, as a single classical choice so
that the tree and its rank certificate agree definitionally. -/
noncomputable def outsideEdge (C : HeavyCycle c p) (hreach : ReachesCycle (c:=c) C)
    (v : Fin (L-1) → α) (hv : ∀ i, v ≠ C.vert i)
    (hd : 0 < SpectrumBEST.capacityDegree c v) : Fin L → α :=
  Classical.choose (exists_decreasing_edge C hreach ((not_onCycle_iff C v).mpr hv) hd)

theorem outsideEdge_prefix (C : HeavyCycle c p) (hreach : ReachesCycle (c:=c) C)
    (v : Fin (L-1) → α) (hv : ∀ i, v ≠ C.vert i)
    (hd : 0 < SpectrumBEST.capacityDegree c v) :
    OrientedRigidity.winPrefix (outsideEdge C hreach v hv hd) = v :=
  (Classical.choose_spec (exists_decreasing_edge C hreach ((not_onCycle_iff C v).mpr hv) hd)).1

theorem outsideEdge_pos (C : HeavyCycle c p) (hreach : ReachesCycle (c:=c) C)
    (v : Fin (L-1) → α) (hv : ∀ i, v ≠ C.vert i)
    (hd : 0 < SpectrumBEST.capacityDegree c v) :
    0 < c (outsideEdge C hreach v hv hd) :=
  (Classical.choose_spec (exists_decreasing_edge C hreach ((not_onCycle_iff C v).mpr hv) hd)).2.1

theorem outsideEdge_dist_lt (C : HeavyCycle c p) (hreach : ReachesCycle (c:=c) C)
    (v : Fin (L-1) → α) (hv : ∀ i, v ≠ C.vert i)
    (hd : 0 < SpectrumBEST.capacityDegree c v) :
    distToCycle C hreach (OrientedRigidity.winSuffix (outsideEdge C hreach v hv hd)) <
      distToCycle C hreach v :=
  (Classical.choose_spec (exists_decreasing_edge C hreach ((not_onCycle_iff C v).mpr hv) hd)).2.2

/-- The distance itself gives a valid outside rank. -/
noncomputable def outsideTreeOfReach (C : HeavyCycle c p)
    (hreach : ReachesCycle (c:=c) C) : OutsideTree C where
  rank v := distToCycle C hreach v * (p + 1) + p
  rank_ge v _ := by
    have := Nat.zero_le (distToCycle C hreach v * (p + 1))
    omega
  choice v hv hd :=
    ⟨outsideEdge C hreach v hv hd, outsideEdge_prefix C hreach v hv hd,
      outsideEdge_pos C hreach v hv hd⟩
  rank_lt v hv hd := by
    have hdec := outsideEdge_dist_lt C hreach v hv hd
    have hmul := Nat.mul_lt_mul_of_pos_right hdec (by omega : 0 < p + 1)
    show distToCycle C hreach (OrientedRigidity.winSuffix (outsideEdge C hreach v hv hd)) * (p + 1) + p <
      distToCycle C hreach v * (p + 1) + p
    omega

end Outside

section Reach

variable {c : (Fin L → α) → ℕ} {p : ℕ} [NeZero p]

omit [DecidableEq α] in
/-- A directed reachable path in the positive support yields a positive `EdgePath`. -/
theorem nonempty_edgePath_of_reachable {u v : Fin (L-1) → α}
    (h : OrientedRigidity.Reachable OrientedRigidity.winPrefix OrientedRigidity.winSuffix
      (Finset.univ.filter (fun e => 0 < c e)) u v) :
    Nonempty (EdgePath c u v) := by
  induction h with
  | refl => exact ⟨.nil _⟩
  | step f _ hmem htail hhead ih =>
      obtain ⟨q⟩ := ih
      exact ⟨q.snoc f htail hhead (Finset.mem_filter.mp hmem).2⟩

/-- Strong connectivity of the positive support supplies the outside
arborescence input. -/
theorem reachesCycle_of_support_strong (C : HeavyCycle c p)
    (hstrong : ∀ u, 0 < SpectrumBEST.capacityDegree c u →
      ∀ v, 0 < SpectrumBEST.capacityDegree c v →
        OrientedRigidity.Reachable OrientedRigidity.winPrefix OrientedRigidity.winSuffix
          (Finset.univ.filter (fun e => 0 < c e)) u v) :
    ReachesCycle C := by
  intro v hv
  have hcv : 0 < SpectrumBEST.capacityDegree c (C.vert 0) :=
    degree_pos_of_pos (C.tail_edge 0) (Nat.lt_of_lt_of_le (by norm_num) (C.heavy 0))
  exact ⟨C.vert 0, ⟨0, rfl⟩,
    nonempty_edgePath_of_reachable (hstrong v hv (C.vert 0) hcv)⟩

end Reach

/-! ## The type arborescence rooted at a cycle vertex -/

section Arborescence

variable {c : (Fin L → α) → ℕ} {p : ℕ} [NeZero p]

theorem capacityDegree_pos_of_active {r v : Fin (L-1) → α}
    (h : BESTCount.Active (SpectrumBEST.tail c)
      (allEdges (LabelledEulerTour.EdgeCopy c)) r v) :
    0 < SpectrumBEST.capacityDegree c v := by
  have hlen : 0 < (outgoing (SpectrumBEST.tail c)
      (allEdges (LabelledEulerTour.EdgeCopy c)) v).length :=
    List.length_pos_of_ne_nil h.2
  rw [← SpectrumBEST.degree_eq_capacity]
  exact hlen

theorem active_of_capacityDegree_pos {r v : Fin (L-1) → α} (hvr : v ≠ r)
    (hd : 0 < SpectrumBEST.capacityDegree c v) :
    BESTCount.Active (SpectrumBEST.tail c)
      (allEdges (LabelledEulerTour.EdgeCopy c)) r v := by
  refine ⟨hvr, ?_⟩
  intro hnil
  have hzero : BESTCount.degree (SpectrumBEST.tail c)
      (allEdges (LabelledEulerTour.EdgeCopy c)) v = 0 := by
    simp [BESTCount.degree, hnil]
  rw [SpectrumBEST.degree_eq_capacity] at hzero
  omega

/-- Index of a vertex on the cycle, when it lies there. -/
noncomputable def cycleIndex (C : HeavyCycle c p) (v : Fin (L-1) → α) : Option (Fin p) :=
  if h : ∃ i, C.vert i = v then some (Classical.choose h) else none

omit [Fintype α] in
theorem cycleIndex_vert (C : HeavyCycle c p) (i : Fin p) :
    cycleIndex C (C.vert i) = some i := by
  unfold cycleIndex
  rw [dite_eq_left ⟨i, rfl⟩]
  congr 1
  exact C.vert_inj (Classical.choose_spec (show ∃ k, C.vert k = C.vert i from ⟨i, rfl⟩))

omit [Fintype α] in
theorem cycleIndex_none (C : HeavyCycle c p) {v : Fin (L-1) → α}
    (h : ∀ i, v ≠ C.vert i) : cycleIndex C v = none := by
  unfold cycleIndex
  rw [dite_eq_right]
  rintro ⟨i, hi⟩
  exact h i hi.symm

/-- Combined rank: cyclic rank on the cycle, outside rank elsewhere. -/
noncomputable def totalRank (C : HeavyCycle c p) (O : OutsideTree C) (root : Fin p)
    (v : Fin (L-1) → α) : ℕ :=
  match cycleIndex C v with
  | some i => cycleRank root i
  | none => O.rank v

theorem totalRank_vert (C : HeavyCycle c p) (O : OutsideTree C) (root i : Fin p) :
    totalRank C O root (C.vert i) = cycleRank root i := by
  rw [totalRank, cycleIndex_vert]

theorem totalRank_outside (C : HeavyCycle c p) (O : OutsideTree C) (root : Fin p)
    {v : Fin (L-1) → α} (h : ∀ i, v ≠ C.vert i) :
    totalRank C O root v = O.rank v := by
  rw [totalRank, cycleIndex_none C h]

/-- The arborescence: heavy successor on the cycle away from the root,
distance-decreasing edges outside it. -/
noncomputable def cycleChoice (C : HeavyCycle c p) (O : OutsideTree C) (root : Fin p) :
    TypeChoice c (C.vert root) := by
  intro v
  by_cases h : ∃ i, C.vert i = v.val
  · refine ⟨C.edge (Classical.choose h), ?_, ?_⟩
    · rw [C.tail_edge]
      exact Classical.choose_spec h
    · exact Nat.lt_of_lt_of_le (by norm_num) (C.heavy (Classical.choose h))
  · exact O.choice v.val (fun i hi => h ⟨i, hi.symm⟩)
      (capacityDegree_pos_of_active v.property)

theorem cycleChoice_onCycle (C : HeavyCycle c p) (O : OutsideTree C) (root : Fin p)
    (v : ActiveTypes c (C.vert root)) (h : ∃ i, C.vert i = v.val) :
    (cycleChoice C O root v).val = C.edge (Classical.choose h) := by
  simp only [cycleChoice, dite_eq_left h]

theorem cycleChoice_outside (C : HeavyCycle c p) (O : OutsideTree C) (root : Fin p)
    (v : ActiveTypes c (C.vert root)) (h : ¬ ∃ i, C.vert i = v.val) :
    (cycleChoice C O root v).val =
      (O.choice v.val (fun i hi => h ⟨i, hi.symm⟩)
        (capacityDegree_pos_of_active v.property)).val := by
  simp only [cycleChoice, dite_eq_right h]

theorem cycleTypeTree_rank (C : HeavyCycle c p) (O : OutsideTree C) (root : Fin p) :
    ∀ v : ActiveTypes c (C.vert root),
      totalRank C O root (OrientedRigidity.winSuffix ((cycleChoice C O root) v).val) <
        totalRank C O root v.val := by
  intro v
  by_cases h : ∃ i, C.vert i = v.val
  · obtain ⟨i, hi⟩ := h
    have hch := cycleChoice_onCycle C O root v ⟨i, hi⟩
    have hidx : Classical.choose (show ∃ k, C.vert k = v.val from ⟨i, hi⟩) = i :=
      C.vert_inj ((Classical.choose_spec (show ∃ k, C.vert k = v.val from ⟨i, hi⟩)).trans hi.symm)
    have hroot : i ≠ root := by
      intro heq
      exact v.property.1 (by rw [← hi, heq])
    rw [hch, hidx]
    calc totalRank C O root (OrientedRigidity.winSuffix (C.edge i))
        = cycleRank root (i + 1) := by rw [C.head_edge, totalRank_vert]
      _ < cycleRank root i := cycleRank_next_lt hroot
      _ = totalRank C O root v.val := by rw [← hi, totalRank_vert]
  · have hout : ∀ i, v.val ≠ C.vert i := fun i hi => h ⟨i, hi.symm⟩
    have hd : 0 < SpectrumBEST.capacityDegree c v.val :=
      capacityDegree_pos_of_active v.property
    have hch := cycleChoice_outside C O root v h
    rw [hch, totalRank_outside C O root hout]
    set w := OrientedRigidity.winSuffix (O.choice v.val hout hd).val
    by_cases hwC : ∃ i, C.vert i = w
    · have hrank : p ≤ O.rank v.val := O.rank_ge v.val hout
      have hwlt : totalRank C O root w < p := by
        have hspec : C.vert (Classical.choose hwC) = w := Classical.choose_spec hwC
        calc totalRank C O root w
            = totalRank C O root (C.vert (Classical.choose hwC)) := by rw [hspec]
          _ = cycleRank root (Classical.choose hwC) := totalRank_vert C O root _
          _ < p := cycleRank_lt_period root _
      omega
    · have hwout : ∀ i, w ≠ C.vert i := fun i hi => hwC ⟨i, hi.symm⟩
      rw [totalRank_outside C O root hwout]
      exact O.rank_lt v.val hout hd

/-- The type arborescence rooted at a branching cycle vertex. -/
noncomputable def cycleTypeTree (C : HeavyCycle c p) (O : OutsideTree C)
    (root : Fin p) : TypeTree c (C.vert root) :=
  ⟨cycleChoice C O root, ⟨fun v => totalRank C O root v,
    cycleTypeTree_rank C O root⟩⟩

end Arborescence

/-! ## The BEST weight inequality and the main structural theorem -/

section Main

variable {c : (Fin L → α) → ℕ} {p : ℕ} [NeZero p]

/-- The integer form of the normalized BEST identity. -/
theorem treeCount_mul_factorial_eq {r : Fin (L-1) → α}
    (hbest : SpectrumBEST.bestWeight c r = 1) :
    SpectrumBEST.treeCount c r *
        (∏ v, (SpectrumBEST.capacityDegree c v - 1).factorial) =
      ∏ w, (c w).factorial := by
  unfold SpectrumBEST.bestWeight at hbest
  have hden : (0:ℚ) < ∏ w, ((c w).factorial:ℚ) :=
    Finset.prod_pos (fun w _ => by exact_mod_cast Nat.factorial_pos (c w))
  have h := (div_eq_iff hden.ne').mp hbest
  rw [one_mul] at h
  exact_mod_cast h

/-- At normalized BEST weight one the tree count is exactly the product of
the local factors. -/
theorem treeCount_eq_prod_local {r : Fin (L-1) → α}
    (hbest : SpectrumBEST.bestWeight c r = 1)
    (h2 : AtMostTwoOut c) (hh : HeavyOutUnique c) :
    SpectrumBEST.treeCount c r = ∏ v, localDegree c v := by
  have hnum := treeCount_mul_factorial_eq (c:=c) hbest
  have hlocal : (∏ v, localDegree c v) *
      (∏ v, (SpectrumBEST.capacityDegree c v - 1).factorial) =
      ∏ w, (c w).factorial := by
    rw [← Finset.prod_mul_distrib,
      ← Finset.prod_fiberwise Finset.univ OrientedRigidity.winPrefix
        (fun w => (c w).factorial)]
    exact Finset.prod_congr rfl (fun v _ => localDegree_mul_factorial c h2 hh v)
  have hpos : (∏ v, (SpectrumBEST.capacityDegree c v - 1).factorial) ≠ 0 :=
    (Nat.prod_factorial_pos _ _).ne'
  exact mul_right_cancel₀ hpos (hnum.trans hlocal.symm)

/-- Inactive vertices contribute one to the local product. -/
theorem prod_localDegree_eq_prod_active (C : HeavyCycle c p) {root : Fin p}
    (hroot : Branching c (C.vert root)) :
    (∏ v : Fin (L-1) → α, localDegree c v) =
      ∏ v : ActiveTypes c (C.vert root), localDegree c v.val := by
  have h1 : (∏ v : Fin (L-1) → α, localDegree c v) =
      ∏ v : Fin (L-1) → α,
        (if hv : BESTCount.Active (SpectrumBEST.tail c)
            (allEdges (LabelledEulerTour.EdgeCopy c)) (C.vert root) v
          then localDegree c v else 1) := by
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : BESTCount.Active (SpectrumBEST.tail c)
        (allEdges (LabelledEulerTour.EdgeCopy c)) (C.vert root) v
    · simp [hv]
    · have hloc : localDegree c v = 1 := by
        by_cases hvr : v = C.vert root
        · subst hvr
          exact localDegree_of_branching hroot
        · have hd0 : SpectrumBEST.capacityDegree c v = 0 := by
            by_contra hd
            exact hv (active_of_capacityDegree_pos hvr (Nat.pos_of_ne_zero hd))
          have hnb : ¬ Branching c v := by
            rintro ⟨a, b, ha, hb, _, hca, _⟩
            have := degree_pos_of_pos ha hca
            omega
          simp [localDegree, hnb, hd0]
      simp [hv, hloc]
  rw [h1, Finset.prod_dite]
  simp only [Finset.prod_const_one, mul_one]
  apply Fintype.prod_equiv (Equiv.subtypeEquivRight (fun v => by simp))
  intro v
  rfl

/-- Weight of the constructed arborescence is at least twice the local
product when a second cycle vertex branches. -/
theorem two_mul_prod_local_le_treeWeight (C : HeavyCycle c p) (O : OutsideTree C)
    {root : Fin p} (hroot : Branching c (C.vert root))
    {j : Fin p} (hj : j ≠ root) (hbranch : Branching c (C.vert j)) :
    2 * (∏ v : Fin (L-1) → α, localDegree c v) ≤
      ∏ v : ActiveTypes c (C.vert root), c ((cycleTypeTree C O root).val v).val := by
  classical
  let t := cycleTypeTree C O root
  let jj : ActiveTypes c (C.vert root) :=
    ⟨C.vert j, active_of_capacityDegree_pos (by
        intro h
        exact hj (C.vert_inj h))
      (degree_pos_of_pos (C.tail_edge j) (Nat.lt_of_lt_of_le (by norm_num) (C.heavy j)))⟩
  have hstep : ∀ v : ActiveTypes c (C.vert root),
      (if v = jj then 2 else 1) * localDegree c v.val ≤ c (t.val v).val := by
    intro v
    by_cases hvj : v = jj
    · subst hvj
      have hch : (t.val jj).val = C.edge j := by
        have h := cycleChoice_onCycle C O root jj (show ∃ i, C.vert i = (C.vert j) from ⟨j, rfl⟩)
        have hidx : Classical.choose (show ∃ i, C.vert i = (C.vert j) from ⟨j, rfl⟩) = j :=
          C.vert_inj (Classical.choose_spec (show ∃ i, C.vert i = (C.vert j) from ⟨j, rfl⟩))
        change (cycleChoice C O root jj).val = C.edge j
        rw [h, hidx]
      rw [ite_eq_left rfl, hch, localDegree_of_branching hbranch]
      simpa using C.heavy j
    · by_cases hbr : Branching c v.val
      · have hpos : 0 < c (t.val v).val := (t.val v).property.2
        rw [ite_eq_right hvj, one_mul, localDegree_of_branching hbr]
        omega
      · have hd : 0 < SpectrumBEST.capacityDegree c v.val :=
          capacityDegree_pos_of_active v.property
        have hchpos : 0 < c (t.val v).val := (t.val v).property.2
        have hpre : OrientedRigidity.winPrefix (t.val v).val = v.val := (t.val v).property.1
        have huniq : ∀ w, OrientedRigidity.winPrefix w = v.val → 0 < c w → w = (t.val v).val := by
          intro w hw hwc
          by_contra hne
          exact hbr ⟨(t.val v).val, w, hpre, hw, fun h => hne h.symm, hchpos, hwc⟩
        let s : Finset (Fin L → α) := Finset.univ.filter (fun w => OrientedRigidity.winPrefix w = v.val)
        have hmem : ∀ w, w ∈ s ↔ OrientedRigidity.winPrefix w = v.val := by simp [s]
        have hsupp : s.filter (fun w => c w ≠ 0) = {(t.val v).val} := by
          apply Finset.Subset.antisymm
          · intro x hx
            simp only [Finset.mem_filter] at hx
            simp [huniq x ((hmem x).mp hx.1) (Nat.pos_of_ne_zero hx.2)]
          · intro x hx
            simp only [Finset.mem_singleton] at hx
            subst hx
            exact Finset.mem_filter.mpr ⟨(hmem _).mpr hpre, hchpos.ne'⟩
        have hsum : SpectrumBEST.capacityDegree c v.val = c (t.val v).val := by
          unfold SpectrumBEST.capacityDegree
          change (∑ w ∈ s, c w) = c (t.val v).val
          rw [sum_filter_support, hsupp, Finset.sum_singleton]
        rw [ite_eq_right hvj, one_mul, localDegree_of_not_branching hbr hd]
        omega
  have hprod := Finset.prod_le_prod (s := Finset.univ) (fun v _ => hstep v)
  rw [Finset.prod_mul_distrib] at hprod
  have hone : (∏ v : ActiveTypes c (C.vert root), (if v = jj then 2 else 1)) = 2 := by
    rw [Finset.prod_eq_single jj]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ jj) h
  rw [hone] at hprod
  rw [prod_localDegree_eq_prod_active C hroot]
  exact hprod

/-- **Main structural theorem.**  A simple heavy cycle has at most one
out-branching vertex. -/
theorem branching_unique_on_heavy_cycle (hbest : BestOne c) (C : HeavyCycle c p)
    (O : OutsideTree C) :
    ∀ i j : Fin p, Branching c (C.vert i) → Branching c (C.vert j) → i = j := by
  intro i j hi hj
  by_contra hne
  have h2 := atMostTwoOut_of_bestOne c hbest
  have hh := heavyOutUnique_of_bestOne c hbest
  have hr : 0 < SpectrumBEST.capacityDegree c (C.vert i) :=
    degree_pos_of_pos (C.tail_edge i) (by have := C.heavy i; omega)
  have hlocal := treeCount_eq_prod_local (c:=c) (r:=C.vert i) (hbest _ hr) h2 hh
  have hweight := two_mul_prod_local_le_treeWeight C O hi (fun h : j = i => hne h.symm) hj
  have htle : (∏ v : ActiveTypes c (C.vert i),
      c ((cycleTypeTree C O i).val v).val) ≤ SpectrumBEST.treeCount c (C.vert i) := by
    rw [SpectrumBESTWeights.treeCount_weight_sum]
    exact Finset.single_le_sum
      (f := fun t : TypeTree c (C.vert i) =>
        ∏ v : ActiveTypes c (C.vert i), c (t.val v).val)
      (fun u _ => Nat.zero_le _) (Finset.mem_univ (cycleTypeTree C O i))
  have hnum := treeCount_mul_factorial_eq (c:=c) (r:=C.vert i) (hbest _ hr)
  have hpos : 0 < SpectrumBEST.treeCount c (C.vert i) := by
    rcases Nat.eq_zero_or_pos (SpectrumBEST.treeCount c (C.vert i)) with h0 | hp
    · rw [h0, zero_mul] at hnum
      exact absurd hnum.symm (Nat.prod_factorial_pos _ _).ne'
    · exact hp
  have htwo : 2 * SpectrumBEST.treeCount c (C.vert i) ≤ SpectrumBEST.treeCount c (C.vert i) := by
    calc 2 * SpectrumBEST.treeCount c (C.vert i)
        = 2 * (∏ v : Fin (L-1) → α, localDegree c v) := by rw [hlocal]
      _ ≤ ∏ v : ActiveTypes c (C.vert i), c ((cycleTypeTree C O i).val v).val := hweight
      _ ≤ SpectrumBEST.treeCount c (C.vert i) := htle
  omega

end Main

#print axioms branching_unique_on_heavy_cycle
#print axioms treeCount_eq_prod_local
#print axioms two_mul_prod_local_le_treeWeight
#print axioms reachesCycle_of_support_strong
#print axioms outsideTreeOfReach

end AssemblyP1.HeavyCycleBranching
