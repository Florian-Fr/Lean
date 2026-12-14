module

public import TopComb.Nerve.Circular.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Finset.Sort

/-!
# Circular arcs and finite witnesses

Circular arcs are nonempty images of real intervals in the circle of circumference one.
Finite witnesses preserve all intersections of a finite family. Cutting at a point outside an
arc gives an order-connected set of real lifts, as used in Proposition 9.2 of arXiv:1410.4336.
-/

@[expose] public section

noncomputable section

open Set AbstractSimplicialComplex
open TopComb.Nerve.Circular
open scoped Classical

namespace NerveArcs

/-- An arc is the nonempty image of an interval in the real line. This includes singleton
arcs, open and half-open arcs, and the whole circle (Section 9 of arXiv:1410.4336). -/
def IsArc (U : Set UnitAddCircle) : Prop :=
  ∃ I : Set ℝ, I.Nonempty ∧ I.OrdConnected ∧ U = (fun t : ℝ => (t : UnitAddCircle)) '' I

theorem IsArc.nonempty {U : Set UnitAddCircle} (hU : IsArc U) : U.Nonempty := by
  obtain ⟨I, hI, -, rfl⟩ := hU
  exact hI.image _

theorem IsArc.isPreconnected {U : Set UnitAddCircle} (hU : IsArc U) : IsPreconnected U := by
  obtain ⟨I, -, hI, rfl⟩ := hU
  exact hI.isPreconnected.image _ (AddCircle.continuous_mk' (1 : ℝ)).continuousOn

/-- Real representatives after cutting the circle at `a`. -/
def cutLift (a : ℝ) (x : UnitAddCircle) : ℝ := AddCircle.equivIco (1 : ℝ) a x

theorem cutLift_mem (a : ℝ) (x : UnitAddCircle) : cutLift a x ∈ Ico a (a + 1) :=
  (AddCircle.equivIco (1 : ℝ) a x).property

@[simp] theorem coe_cutLift (a : ℝ) (x : UnitAddCircle) : (cutLift a x : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

theorem cutLift_coe {a x : ℝ} (hx : x ∈ Ico a (a + 1)) : cutLift a (x : UnitAddCircle) = x :=
  AddCircle.equivIco_coe_of_mem hx

/-- Removing a point outside an arc gives an ordinary interval of real representatives. -/
theorem IsArc.ordConnected_cutLift {U : Set UnitAddCircle} (hU : IsArc U) {a : ℝ}
    (ha : (a : UnitAddCircle) ∉ U) : OrdConnected (cutLift a '' U) := by
  apply IsPreconnected.ordConnected
  apply hU.isPreconnected.image
  apply continuousOn_of_forall_continuousAt
  intro x hx
  exact continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIco (1 : ℝ) a (fun h => ha (h ▸ hx)))

theorem mem_cutLift_image {a x : ℝ} {U : Set UnitAddCircle} (hx : x ∈ Ico a (a + 1)) :
    x ∈ cutLift a '' U ↔ (x : UnitAddCircle) ∈ U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨(x : UnitAddCircle), h, cutLift_coe hx⟩

/-- Every nonempty intersection in a finite family has a witness in one finite set. -/
theorem exists_finite_witnesses {X ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) :
    ∃ W : Finset X, W.Nonempty ∧
      ∀ s : Finset ι, s.Nonempty →
        ((⋂ i ∈ s, U i).Nonempty ↔ ∃ x ∈ W, ∀ i ∈ s, x ∈ U i) := by
  classical
  let Faces := {s : Finset ι // s.Nonempty ∧ (⋂ i ∈ s, U i).Nonempty}
  let : Fintype Faces := Fintype.ofFinite Faces
  choose w hw using fun s : Faces => s.2.2
  let W := Finset.univ.image w
  have witness : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ∃ x ∈ W, ∀ i ∈ s, x ∈ U i := by
    intro s hs hne
    let σ : Faces := ⟨s, hs, hne⟩
    exact ⟨w σ, Finset.mem_image_of_mem w (Finset.mem_univ σ),
      fun i hi => Set.mem_iInter₂.mp (hw σ) i hi⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨x, hx, -⟩ := witness {i} (Finset.singleton_nonempty i) (by simpa using hU i)
  refine ⟨W, ⟨x, hx⟩, fun s hs => ⟨witness s hs, ?_⟩⟩
  rintro ⟨y, -, hy⟩
  exact ⟨y, Set.mem_iInter₂.mpr hy⟩

section OrderedPoints

variable {m : ℕ} [NeZero m]

/-- Lifts in cyclic order beginning with the point indexed by `j`. -/
def rotatedLift (r : Fin m → ℝ) (j q : Fin m) : ℝ :=
  r (j + q) + if j.val + q.val < m then 0 else 1

omit [NeZero m] in
private theorem fin_add_val (j q : Fin m) :
    (j + q).val = if j.val + q.val < m then j.val + q.val else j.val + q.val - m := by
  rw [Fin.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

omit [NeZero m] in
/-- Rotating an ordered set of representatives preserves their strict cyclic order. -/
theorem strictMono_rotatedLift (r : Fin m → ℝ) (hr : StrictMono r)
    (hb : ∀ q, r q ∈ Ico (0 : ℝ) 1) (j : Fin m) : StrictMono (rotatedLift r j) := by
  intro x y hxy
  have hx := fin_add_val j x
  have hy := fin_add_val j y
  have hxy' : x.val < y.val := hxy
  unfold rotatedLift
  split_ifs at hx hy ⊢ with h₁ h₂
  · simp only [add_zero]
    apply hr
    change (j + x).val < (j + y).val
    omega
  · simp only [add_zero]
    linarith [(hb (j + x)).2, (hb (j + y)).1]
  · omega
  · have hlt : r (j + x) < r (j + y) := hr (by
      change (j + x).val < (j + y).val
      omega)
    linarith

omit [NeZero m] in
theorem rotatedLift_mem (r : Fin m → ℝ) (hr : StrictMono r)
    (hb : ∀ q, r q ∈ Ico (0 : ℝ) 1) (j q : Fin m) :
    rotatedLift r j q ∈ Ico (r j) (r j + 1) := by
  have hv := fin_add_val j q
  unfold rotatedLift
  split_ifs at hv ⊢ with h
  · simp only [add_zero]
    constructor
    · apply hr.monotone
      change j.val ≤ (j + q).val
      omega
    · linarith [(hb j).1, (hb (j + q)).2]
  · constructor
    · linarith [(hb j).2, (hb (j + q)).1]
    · have hlt : r (j + q) < r j := hr (by change (j + q).val < j.val; omega)
      linarith

omit [NeZero m] in
@[simp] theorem coe_rotatedLift (r : Fin m → ℝ) (j q : Fin m) :
    (rotatedLift r j q : UnitAddCircle) = (r (j + q) : UnitAddCircle) := by
  unfold rotatedLift
  split_ifs <;> simp

/-- The trace of an arc on finitely many cyclically ordered points is a discrete interval. -/
theorem IsArc.exists_cyclicInterval_trace {U : Set UnitAddCircle} (hU : IsArc U)
    (r : Fin m → ℝ) (hr : StrictMono r) (hb : ∀ q, r q ∈ Ico (0 : ℝ) 1)
    (hne : ∃ q, (r q : UnitAddCircle) ∈ U) :
    ∃ a : Fin m, ∃ k < m, ∀ q,
      (r q : UnitAddCircle) ∈ U ↔ q ∈ cyclicInterval m a k := by
  classical
  by_cases hall : ∀ q, (r q : UnitAddCircle) ∈ U
  · refine ⟨0, m - 1, by have := NeZero.pos m; omega, fun q => ?_⟩
    constructor
    · intro _
      rw [mem_cyclicInterval_iff (by have := NeZero.pos m; omega)]
      simp only [Fin.val_zero]
      left
      have := q.isLt
      omega
    · intro _
      exact hall q
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  let S := Finset.univ.filter fun q : Fin m => (r (j + q) : UnitAddCircle) ∈ U
  have hS : (S : Set (Fin m)) = (rotatedLift r j) ⁻¹' (cutLift (r j) '' U) := by
    ext q
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_preimage]
    rw [mem_cutLift_image (rotatedLift_mem r hr hb j q), coe_rotatedLift]
  have hconn : OrdConnected (S : Set (Fin m)) := by
    rw [hS]
    exact (hU.ordConnected_cutLift hj).preimage_mono
      (strictMono_rotatedLift r hr hb j).monotone
  have hSne : S.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    refine ⟨q - j, ?_⟩
    simpa [S, add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using hq
  let a := S.min' hSne
  let b := S.max' hSne
  have ha : a ∈ S := Finset.min'_mem S hSne
  have hb' : b ∈ S := Finset.max'_mem S hSne
  have hab : a ≤ b := Finset.min'_le S b hb'
  have hk : b.val - a.val < m := by have := b.isLt; omega
  have hinterval : S = cyclicInterval m a (b.val - a.val) := by
    ext q
    rw [mem_cyclicInterval_iff hk]
    have hqa : q ∈ S ↔ a ≤ q ∧ q ≤ b := by
      constructor
      · intro hq
        exact ⟨Finset.min'_le S q hq, Finset.le_max' S q hq⟩
      · intro hq
        exact hconn.out ha hb' hq
    rw [hqa]
    change (a.val ≤ q.val ∧ q.val ≤ b.val) ↔ _
    have := b.isLt
    change a.val ≤ b.val at hab
    omega
  refine ⟨a + j, b.val - a.val, hk, fun q => ?_⟩
  rw [← cyclicInterval_map_addRight a j (b.val - a.val), ← hinterval]
  constructor
  · intro hq
    refine Finset.mem_map.2 ⟨q - j, ?_, by simp⟩
    simpa [S, add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using hq
  · intro hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hq
    simpa [S, add_comm] using hp

end OrderedPoints

end NerveArcs
