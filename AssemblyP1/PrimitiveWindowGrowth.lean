import AssemblyP1.OrientedRigidity
import AssemblyP1.PopulationReduction
import AssemblyP1.GenomeSpectrumFibre
import AssemblyP1.GeometricMAPConsistency

/-!
# Primitive circular window growth: P(k) ≥ min (k+1) G

For a primitive circular word of length `G`, the number `P(k)` of distinct
circular `k`-windows satisfies `P(k) ≥ min (k+1) G`.  The proof follows the
analytical note: `P(k+1) ≥ P(k)` by prefix projection, and if the counts are
equal then every `k`-window has a unique successor and predecessor, so the
window walk is deterministic both ways; the first return gives a shift that
fixes the word, contradicting primitivity unless `P(k) = G`.

Uses actual `Fin G → α` words and the existing rotation-freeness criterion
`primitive_iff_free_rotations`; no new axioms.
-/

namespace AssemblyP1.PrimitiveWindowGrowth

open Finset OrientedRigidity PopulationReduction
open GenomeSpectrumFibre GeometricMAPConsistency
open scoped Classical BigOperators

set_option linter.unusedSectionVars false

variable {α : Type} [DecidableEq α]
variable {G : ℕ} (hG : 0 < G) (S : Fin G → α)

/-! ## Basic counting facts -/

/-- At most `G` distinct `k`-windows (image of `G` starts). -/
theorem card_support_le (k : ℕ) : (support hG S (L := k)).card ≤ G := by
  calc (support hG S (L := k)).card
      ≤ Finset.univ.card := Finset.card_image_le
    _ = G := by simp [Fintype.card_fin]

/-- There is exactly one empty window. -/
theorem card_support_zero : (support hG S (L := 0)).card = 1 := by
  have hall : ∀ w₁ w₂ : Fin 0 → α, w₁ = w₂ := fun w₁ w₂ =>
    funext fun i => Fin.elim0 i
  have hsub : support hG S (L := 0) = {window hG S ⟨0, hG⟩} := by
    ext w
    simp only [support, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      exact hall _ _
    · intro h
      subst h
      exact ⟨⟨0, hG⟩, rfl⟩
  rw [hsub, Finset.card_singleton]

/-! ## Projections between window lengths -/

/-- Drop the last letter of a `(k+1)`-window. -/
def prefFun (k : ℕ) (w : Fin (k + 1) → α) : Fin k → α :=
  fun d => w ⟨d.val, Nat.lt_succ_of_lt d.isLt⟩

/-- Drop the first letter of a `(k+1)`-window. -/
def suffFun (k : ℕ) (w : Fin (k + 1) → α) : Fin k → α :=
  fun d => w ⟨d.val + 1, Nat.succ_lt_succ d.isLt⟩

theorem pre_window (k : ℕ) (r : Fin G) :
    prefFun k (window (L := k + 1) hG S r) = window (L := k) hG S r := by
  funext d
  rfl

theorem suf_window (k : ℕ) (t : Fin G) :
    suffFun k (window (L := k + 1) hG S t)
      = window (L := k) hG S ⟨(t.val + 1) % G, Nat.mod_lt _ hG⟩ := by
  funext d
  have e1 : suffFun k (window (L := k + 1) hG S t) d
      = S ⟨(t.val + (d.val + 1)) % G, Nat.mod_lt _ hG⟩ := rfl
  have e2 : window (L := k) hG S ⟨(t.val + 1) % G, Nat.mod_lt _ hG⟩ d
      = S ⟨(((t.val + 1) % G) + d.val) % G, Nat.mod_lt _ hG⟩ := rfl
  rw [e1, e2]
  have hval : (t.val + (d.val + 1)) % G = (((t.val + 1) % G) + d.val) % G := by
    have h1 : (((t.val + 1) % G) + d.val) % G = (t.val + 1 + d.val) % G :=
      Nat.mod_add_mod _ _ _
    have h2 : (t.val + 1 + d.val) = (t.val + (d.val + 1)) := by omega
    rw [h1, h2]
  have hFin : (⟨(t.val + (d.val + 1)) % G, Nat.mod_lt _ hG⟩ : Fin G)
      = ⟨(((t.val + 1) % G) + d.val) % G, Nat.mod_lt _ hG⟩ := Fin.ext hval
  rw [hFin]

/-- Prefix projection: every `k`-window extends to a `(k+1)`-window. -/
theorem support_prefix_image (k : ℕ) :
    support hG S (L := k)
      = (support hG S (L := k + 1)).image (prefFun k) := by
  ext w
  simp only [support, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨window (L := k + 1) hG S r, ⟨r, rfl⟩, pre_window hG S k r⟩
  · rintro ⟨a, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (pre_window hG S k t).symm⟩

/-- Suffix projection: every `k`-window is the suffix of a `(k+1)`-window. -/
theorem support_suffix_image (k : ℕ) :
    support hG S (L := k)
      = (support hG S (L := k + 1)).image (suffFun k) := by
  ext w
  simp only [support, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩
    have hr := r.isLt
    have key : ((r.val + G - 1) % G + 1) % G = r.val := by
      have h1 : ((r.val + G - 1) % G + 1) % G = (r.val + G - 1 + 1) % G :=
        Nat.mod_add_mod _ _ _
      have h2 : r.val + G - 1 + 1 = r.val + G := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    refine ⟨window (L := k + 1) hG S ⟨(r.val + G - 1) % G, Nat.mod_lt _ hG⟩,
      ⟨_, rfl⟩, ?_⟩
    rw [suf_window]
    congr 1
    apply Fin.ext
    simp only []
    exact key
  · rintro ⟨a, ⟨t, rfl⟩, rfl⟩
    exact ⟨⟨(t.val + 1) % G, Nat.mod_lt _ hG⟩, (suf_window hG S k t).symm⟩

/-- Monotonicity `P(k) ≤ P(k+1)` by prefix projection. -/
theorem card_support_mono (k : ℕ) :
    (support hG S (L := k)).card ≤ (support hG S (L := k + 1)).card := by
  have himg := support_prefix_image (hG := hG) (S := S) (k := k)
  rw [himg]
  exact Finset.card_image_le

/-! ## Unique extension from equal counts -/

/-- Equal window counts make the prefix projection injective. -/
theorem pre_injOn_of_eq {k : ℕ}
    (h : (support hG S (L := k + 1)).card = (support hG S (L := k)).card) :
    Set.InjOn (prefFun k) (↑(support hG S (L := k + 1)) : Set (Fin (k + 1) → α)) := by
  have himg := support_prefix_image (hG := hG) (S := S) (k := k)
  have hcard : ((support hG S (L := k + 1)).image (prefFun k)).card
      = (support hG S (L := k + 1)).card := by
    rw [← himg]
    exact h.symm
  exact Finset.card_image_iff.mp hcard

/-- Equal window counts make the suffix projection injective. -/
theorem suf_injOn_of_eq {k : ℕ}
    (h : (support hG S (L := k + 1)).card = (support hG S (L := k)).card) :
    Set.InjOn (suffFun k) (↑(support hG S (L := k + 1)) : Set (Fin (k + 1) → α)) := by
  have himg := support_suffix_image (hG := hG) (S := S) (k := k)
  have hcard : ((support hG S (L := k + 1)).image (suffFun k)).card
      = (support hG S (L := k + 1)).card := by
    rw [← himg]
    exact h.symm
  exact Finset.card_image_iff.mp hcard

/-! ## The deterministic window walk -/

/-- `k`-window at integer start `r` (modulo `G`). -/
def walkWin (k : ℕ) (r : ℕ) : Fin k → α :=
  window hG S ⟨r % G, Nat.mod_lt _ hG⟩

theorem walkWin_mem (k r : ℕ) : walkWin hG S k r ∈ support hG S (L := k) :=
  Finset.mem_image.mpr ⟨⟨r % G, Nat.mod_lt _ hG⟩, Finset.mem_univ _, rfl⟩

theorem walkWin_add_G (k r : ℕ) : walkWin hG S k (r + G) = walkWin hG S k r := by
  unfold walkWin
  congr 1
  apply Fin.ext
  show (r + G) % G = r % G
  exact Nat.add_mod_right r G

/-- `(k+1)`-window at integer start `r`. -/
def walkEdge (k : ℕ) (r : ℕ) : Fin (k + 1) → α :=
  window (L := k + 1) hG S ⟨r % G, Nat.mod_lt _ hG⟩

theorem walkEdge_mem (k r : ℕ) :
    walkEdge hG S k r ∈ support hG S (L := k + 1) :=
  Finset.mem_image.mpr ⟨⟨r % G, Nat.mod_lt _ hG⟩, Finset.mem_univ _, rfl⟩

theorem walk_pre (k r : ℕ) :
    prefFun k (walkEdge hG S k r) = walkWin hG S k r :=
  pre_window hG S k _

theorem walk_suf (k r : ℕ) :
    suffFun k (walkEdge hG S k r) = walkWin hG S k (r + 1) := by
  have h1 : suffFun k (walkEdge hG S k r)
      = window (L := k) hG S ⟨(r % G + 1) % G, Nat.mod_lt _ hG⟩ := by
    unfold walkEdge
    exact suf_window hG S k _
  rw [h1]
  unfold walkWin
  congr 1
  apply Fin.ext
  show ((r % G + 1) % G) = ((r + 1) % G)
  exact Nat.mod_add_mod _ _ _

/-- Forward determinism: equal windows have equal successors. -/
theorem walk_step_fwd {k : ℕ}
    (hpre : Set.InjOn (prefFun k) (↑(support hG S (L := k + 1)) :
      Set (Fin (k + 1) → α)))
    (a b : ℕ) (h : walkWin hG S k a = walkWin hG S k b) :
    walkWin hG S k (a + 1) = walkWin hG S k (b + 1) := by
  have hea : walkEdge hG S k a ∈ support hG S (L := k + 1) :=
    walkEdge_mem hG S k a
  have heb : walkEdge hG S k b ∈ support hG S (L := k + 1) :=
    walkEdge_mem hG S k b
  have hpre_eq : prefFun k (walkEdge hG S k a) = prefFun k (walkEdge hG S k b) := by
    rw [walk_pre, walk_pre, h]
  have heq : walkEdge hG S k a = walkEdge hG S k b :=
    hpre (Finset.mem_coe.mpr hea) (Finset.mem_coe.mpr heb) hpre_eq
  have h1 : walkWin hG S k (a + 1) = suffFun k (walkEdge hG S k a) :=
    (walk_suf hG S k a).symm
  have h2 : walkWin hG S k (b + 1) = suffFun k (walkEdge hG S k b) :=
    (walk_suf hG S k b).symm
  rw [h1, h2, heq]

/-- The suffix of the edge one step back is the current window. -/
theorem walk_suf_pred (k : ℕ) (a : ℕ) (ha : 1 ≤ a) :
    suffFun k (window (L := k + 1) hG S ⟨(a - 1) % G, Nat.mod_lt _ hG⟩)
      = walkWin hG S k a := by
  rw [suf_window]
  unfold walkWin
  congr 1
  apply Fin.ext
  show (((a - 1) % G + 1) % G) = (a % G)
  rw [Nat.mod_add_mod]
  congr 1
  omega

/-- Backward determinism: equal windows have equal predecessors. -/
theorem walk_step_bwd {k : ℕ}
    (hsuf : Set.InjOn (suffFun k) (↑(support hG S (L := k + 1)) :
      Set (Fin (k + 1) → α)))
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : walkWin hG S k a = walkWin hG S k b) :
    walkWin hG S k (a - 1) = walkWin hG S k (b - 1) := by
  have eam : window (L := k + 1) hG S ⟨(a - 1) % G, Nat.mod_lt _ hG⟩ ∈
      support hG S (L := k + 1) :=
    Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have ebm : window (L := k + 1) hG S ⟨(b - 1) % G, Nat.mod_lt _ hG⟩ ∈
      support hG S (L := k + 1) :=
    Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hsuf_eq : suffFun k (window (L := k + 1) hG S ⟨(a - 1) % G, Nat.mod_lt _ hG⟩)
      = suffFun k (window (L := k + 1) hG S ⟨(b - 1) % G, Nat.mod_lt _ hG⟩) := by
    rw [walk_suf_pred hG S k a ha, walk_suf_pred hG S k b hb]
    exact h
  have heq := hsuf (Finset.mem_coe.mpr eam) (Finset.mem_coe.mpr ebm) hsuf_eq
  have h1 : walkWin hG S k (a - 1) = prefFun k (window (L := k + 1) hG S ⟨(a - 1) % G, Nat.mod_lt _ hG⟩) :=
    (pre_window hG S k _).symm
  have h2 : walkWin hG S k (b - 1) = prefFun k (window (L := k + 1) hG S ⟨(b - 1) % G, Nat.mod_lt _ hG⟩) :=
    (pre_window hG S k _).symm
  rw [h1, h2, heq]

/-- Descending both indices preserves window equality. -/
theorem walk_descend {k : ℕ}
    (hsuf : Set.InjOn (suffFun k) (↑(support hG S (L := k + 1)) :
      Set (Fin (k + 1) → α)))
    (t a b : ℕ) (ha : t ≤ a) (hb : t ≤ b)
    (h : walkWin hG S k a = walkWin hG S k b) :
    walkWin hG S k (a - t) = walkWin hG S k (b - t) := by
  induction t generalizing a b with
  | zero => simpa using h
  | succ t ih =>
    have e1 : a - (t + 1) = (a - 1) - t := by omega
    have e2 : b - (t + 1) = (b - 1) - t := by omega
    rw [e1, e2]
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have h1 : walkWin hG S k (a - 1) = walkWin hG S k (b - 1) :=
      walk_step_bwd hG S hsuf a b ha1 hb1 h
    exact ih (a - 1) (b - 1) (by omega) (by omega) h1

/-- Periodicity from a cyclic window walk. -/
theorem shift_of_cycle {k d : ℕ}
    (hpre : Set.InjOn (prefFun k) (↑(support hG S (L := k + 1)) :
      Set (Fin (k + 1) → α)))
    (hd : walkWin hG S k d = walkWin hG S k 0) (r : ℕ) :
    walkWin hG S k (r + d) = walkWin hG S k r := by
  induction r with
  | zero => simpa using hd
  | succ t ih =>
    have h1 := walk_step_fwd hG S hpre (t + d) t ih
    have e : (t + 1) + d = t + d + 1 := by omega
    rw [e]
    exact h1

/-! ## Shift invariance contradicts primitivity -/

/-- A fixing shift below `G` refutes power-primitivity. -/
theorem not_primitive_of_cyc_shift {d : ℕ} (hd0 : 0 < d) (hdG : d < G)
    (hshift : ∀ i : ℕ, cyc hG S i = cyc hG S (i + d)) :
    ¬ PopulationReduction.IsPrimitive S := by
  have hGne : NeZero G := ⟨hG.ne'⟩
  intro hprim
  set Z := zWord (G := G) S with hZ
  have hfin : finSpelling Z = S := finSpelling_zWord S
  have hprimZ : PopulationReduction.IsPrimitive (finSpelling Z) := by rw [hfin]; exact hprim
  have hfree := (primitive_iff_free_rotations (G := G) Z).mp hprimZ
  have hj : (d : ZMod G) ≠ 0 := by
    intro hcon
    have h1 : (d : ZMod G).val = (0 : ZMod G).val := congrArg ZMod.val hcon
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdG, ZMod.val_zero] at h1
    omega
  have hrot : GenomeOrbitAdapter.rotWord Z (d : ZMod G) = Z := by
    funext z
    show Z (z + (d : ZMod G)) = Z z
    have e : (z + (d : ZMod G)).val = (z.val + d) % G := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hdG]
    have hsh := hshift z.val
    unfold cyc at hsh
    have hFin : (⟨(z + (d : ZMod G)).val, ZMod.val_lt _⟩ : Fin G)
        = ⟨(z.val + d) % G, Nat.mod_lt _ hG⟩ := Fin.ext e
    have hbase : Z (z + (d : ZMod G)) = S ⟨(z.val + d) % G, Nat.mod_lt _ hG⟩ := by
      rw [hZ]
      show S ⟨(z + (d : ZMod G)).val, _⟩ = _
      rw [hFin]
    have hbas0 : Z z = S ⟨z.val, z.val_lt⟩ := rfl
    rw [hbase, hbas0]
    have hFin : (⟨z.val % G, Nat.mod_lt _ hG⟩ : Fin G) = ⟨z.val, z.val_lt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt z.val_lt)
    rw [hFin] at hsh
    rw [← hsh]
  exact hj (hfree _ hrot)

/-! ## Equal counts force full support -/

/-- The first letter of a `k`-window is the underlying symbol (`1 ≤ k`). -/
theorem walk_first (k : ℕ) (hk : 1 ≤ k) (r : ℕ) :
    cyc hG S r = walkWin hG S k r ⟨0, hk⟩ := by
  unfold walkWin cyc window
  congr 1
  apply Fin.ext
  show r % G = (r % G + 0) % G
  rw [Nat.add_zero, Nat.mod_mod]

/-- Equal counts at positive length force full support. -/
theorem eq_card_imp_full (hprim : PopulationReduction.IsPrimitive S) (k : ℕ) (hk : 1 ≤ k)
    (h : (support hG S (L := k + 1)).card = (support hG S (L := k)).card) :
    (support hG S (L := k)).card = G := by
  by_contra hne
  have hle := card_support_le hG S k
  have hlt : (support hG S (L := k)).card < G := by omega
  have hpre := pre_injOn_of_eq hG S h
  have hsuf := suf_injOn_of_eq hG S h
  have hex : ∃ m, 1 ≤ m ∧ walkWin hG S k m = walkWin hG S k 0 := by
    refine ⟨G, hG, ?_⟩
    have h0 : walkWin hG S k G = walkWin hG S k 0 := by
      unfold walkWin
      congr 1
      apply Fin.ext
      show G % G = 0 % G
      rw [Nat.mod_self, Nat.zero_mod]
    exact h0
  have hexW : walkWin hG S k G = walkWin hG S k 0 := by
    unfold walkWin
    congr 1
    apply Fin.ext
    show G % G = 0 % G
    rw [Nat.mod_self, Nat.zero_mod]
  have hex : ∃ m, 1 ≤ m ∧ walkWin hG S k m = walkWin hG S k 0 := ⟨G, hG, hexW⟩
  set d := Nat.find hex with hd_def
  have hd1 : 1 ≤ d := (Nat.find_spec hex).1
  have hdW : walkWin hG S k d = walkWin hG S k 0 := (Nat.find_spec hex).2
  have hdmin : ∀ m, 1 ≤ m → m < d → walkWin hG S k m ≠ walkWin hG S k 0 := by
    intro m hm1 hmd hcon
    exact absurd (Nat.find_min' hex ⟨hm1, hcon⟩) (by omega)
  obtain ⟨d, hd1, hdW, hdmin⟩ : ∃ d, 1 ≤ d ∧ walkWin hG S k d = walkWin hG S k 0 ∧
      ∀ m, 1 ≤ m → m < d → walkWin hG S k m ≠ walkWin hG S k 0 :=
    ⟨d, hd1, hdW, hdmin⟩
  have hzero_of : ∀ i j, i ≤ j → walkWin hG S k i = walkWin hG S k j →
      walkWin hG S k 0 = walkWin hG S k (j - i) := by
    intro i j hij heq
    have h := walk_descend hG S hsuf i i j le_rfl hij heq
    rwa [Nat.sub_self] at h
  have hinj : Set.InjOn (walkWin hG S k) ↑(Finset.range d) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
    rcases le_total r₁ r₂ with hle | hle
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · exfalso
        have h0 := hzero_of r₁ r₂ hle heq
        have hpos : 1 ≤ r₂ - r₁ := by omega
        have hlt' : r₂ - r₁ < d := by omega
        exact hdmin _ hpos hlt' h0.symm
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · exfalso
        have h0 := hzero_of r₂ r₁ hle heq.symm
        have hpos : 1 ≤ r₁ - r₂ := by omega
        have hlt' : r₁ - r₂ < d := by omega
        exact hdmin _ hpos hlt' h0.symm
  have hd_le : d ≤ (support hG S (L := k)).card := by
    have himg : ((Finset.range d).image (walkWin hG S k)).card = d := by
      rw [Finset.card_image_iff.mpr hinj, Finset.card_range]
    have hsub : (Finset.range d).image (walkWin hG S k)
        ⊆ support hG S (L := k) := by
      intro w hw
      simp only [Finset.mem_image, Finset.mem_range] at hw
      obtain ⟨r, _, rfl⟩ := hw
      exact walkWin_mem hG S k r
    calc d = _ := himg.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hdG : d < G := by omega
  have hper := shift_of_cycle hG S hpre hdW
  have hshift : ∀ i : ℕ, cyc hG S i = cyc hG S (i + d) := by
    intro i
    have e1 := walk_first hG S k hk i
    have e2 := walk_first hG S k hk (i + d)
    rw [e1, e2, hper i]
  exact absurd hprim (not_primitive_of_cyc_shift hG S hd1 hdG hshift)

/-- Equal counts at lengths 0/1 force `G = 1`. -/
theorem eq_card_imp_full_zero (hprim : PopulationReduction.IsPrimitive S)
    (h : (support hG S (L := 1)).card = (support hG S (L := 0)).card) :
    (support hG S (L := 0)).card = G := by
  have hP0 := card_support_zero hG S
  by_contra hne
  have hG1 : 1 < G := by omega
  have h1 : (support hG S (L := 1)).card = 1 := by omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp h1
  have hall : ∀ t : Fin G, window hG S (L := 1) t = v₀ := by
    intro t
    have hm : window hG S (L := 1) t ∈ support hG S (L := 1) :=
      Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    rw [hv₀] at hm
    exact Finset.mem_singleton.mp hm
  have hconst : ∀ t : Fin G, S t = v₀ ⟨0, by omega⟩ := by
    intro t
    have hwt := hall t
    have h2 : window hG S (L := 1) t ⟨0, by omega⟩ = S t := by
      unfold window cyc
      congr 1
      apply Fin.ext
      show (t.val + 0) % G = t.val
      rw [Nat.add_zero, Nat.mod_eq_of_lt t.isLt]
    rw [← h2, hwt]
  have hshift : ∀ i : ℕ, cyc hG S i = cyc hG S (i + 1) := by
    intro i
    unfold cyc
    have e1 : S ⟨i % G, Nat.mod_lt _ hG⟩ = v₀ ⟨0, by omega⟩ :=
      hconst ⟨i % G, Nat.mod_lt _ hG⟩
    have e2 : S ⟨(i + 1) % G, Nat.mod_lt _ hG⟩ = v₀ ⟨0, by omega⟩ :=
      hconst ⟨(i + 1) % G, Nat.mod_lt _ hG⟩
    rw [e1, e2]
  exact absurd hprim
    (not_primitive_of_cyc_shift hG S (by omega : 0 < 1) hG1 hshift)

/-! ## The growth bound -/

/-- Primitive circular words gain a new window at every length below `G`. -/
theorem primitive_card_support_ge (hprim : PopulationReduction.IsPrimitive S) (k : ℕ) (hk : k < G) :
    k + 1 ≤ (support hG S (L := k)).card := by
  revert hk
  induction k with
  | zero =>
    intro
    rw [card_support_zero hG S]
  | succ k ih =>
    intro hk1
    have hk : k < G := by omega
    have ihk := ih hk
    have hmono := card_support_mono hG S k
    rcases eq_or_lt_of_le hmono with heq | hlt
    · have hfull : (support hG S (L := k)).card = G := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · have e01 : (0 : ℕ) + 1 = 1 := by omega
          rw [e01] at heq
          exact eq_card_imp_full_zero hG S hprim heq.symm
        · exact eq_card_imp_full hG S hprim k hpos heq.symm
      omega
    · omega

#print axioms card_support_le
#print axioms card_support_zero
#print axioms support_prefix_image
#print axioms support_suffix_image
#print axioms card_support_mono
#print axioms pre_injOn_of_eq
#print axioms suf_injOn_of_eq
#print axioms walk_step_fwd
#print axioms walk_step_bwd
#print axioms shift_of_cycle
#print axioms not_primitive_of_cyc_shift
#print axioms eq_card_imp_full
#print axioms eq_card_imp_full_zero
#print axioms primitive_card_support_ge

end AssemblyP1.PrimitiveWindowGrowth
