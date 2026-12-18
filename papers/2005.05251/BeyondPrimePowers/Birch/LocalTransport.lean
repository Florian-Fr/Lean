module

public import BeyondPrimePowers.Birch.LabelComparison
public import BeyondPrimePowers.Birch.LocalDrawing
public import BeyondPrimePowers.Birch.WindingMatching

@[expose] public section

/-!
# Comparing local viewpoint transports

The square identity bounds the exceptional pairs in the finite majority theorem. A neighborhood
may excluded one vertex to handle paths that pass through that vertex.
-/

namespace BeyondPrimePowers.Birch

open Finset Set TopComb.Planar
open scoped unitInterval

noncomputable section

variable {N q : ℕ} {D : Drawing N} {x y : ℂ}

/-- A choice of angle lifts and component labels at a point off the drawing. -/
structure Drawing.Viewpoint (D : Drawing N) (q : ℕ) (x : ℂ) where
  offTrace : x ∉ D.trace
  lifts : D.VertexLifts offTrace
  labels : ComponentLabels (D.edgeLabel offTrace lifts) q

namespace Drawing.Viewpoint

/-- The deletion budget left after choosing component labels. -/
def budget (X : D.Viewpoint q x) : ℕ := q - 1 - X.labels.removed.card

theorem removed_add_budget (X : D.Viewpoint q x) :
    X.labels.removed.card + X.budget = q - 1 :=
  Nat.add_sub_of_le X.labels.card_removed

/-- Transport along a path, with a zero bit when the path hits the indexed vertex. -/
def pathBit (X : D.Viewpoint q x) (Y : D.Viewpoint q y) (η : Path x y) (i : Fin (N + 1)) :
    ZMod 2 := by
  classical
  exact if h : ∀ t, D.vertex i ≠ η t then
    D.vertexTransport X.offTrace Y.offTrace η X.lifts Y.lifts i h else 0

theorem pathBit_of_avoids (X : D.Viewpoint q x) (Y : D.Viewpoint q y) (η : Path x y)
    (i : Fin (N + 1)) (h : ∀ t, D.vertex i ≠ η t) :
    X.pathBit Y η i = (D.vertexTransport X.offTrace Y.offTrace η X.lifts Y.lifts i h : ZMod 2) := by
  classical
  exact dite_eq_left h

@[simp] theorem pathBit_symm (X : D.Viewpoint q x) (Y : D.Viewpoint q y) (η : Path x y)
    (i : Fin (N + 1)) : Y.pathBit X η.symm i = X.pathBit Y η i := by
  classical
  have hs : (∀ t, D.vertex i ≠ η.symm t) ↔ ∀ t, D.vertex i ≠ η t := by
    simp only [Path.symm_apply, Function.comp_apply]
    refine ⟨fun h t => ?_,fun h t => h (unitInterval.symm t)⟩
    simpa only [unitInterval.symm_symm] using h (unitInterval.symm t)
  by_cases h : ∀ t, D.vertex i ≠ η t
  · rw [Y.pathBit_of_avoids X η.symm i (hs.mpr h), X.pathBit_of_avoids Y η i h]
    have he : movingDirectionPath η.symm (D.vertex i) (hs.mpr h) =
        (movingDirectionPath η (D.vertex i) h).symm := Path.ext rfl
    rw [Drawing.vertexTransport, Drawing.vertexTransport, he, angleIncrement_symm,
      Int.cast_neg, ZMod.neg_eq_self_mod_two]
  · simp only [pathBit, dite_eq_right h, dite_eq_right (fun hh => h (hs.mp hh))]

@[simp] theorem pathBit_refl (X : D.Viewpoint q x) (i : Fin (N + 1)) :
    X.pathBit X (Path.refl x) i = 0 := by
  have h (t : I) : D.vertex i ≠ Path.refl x t :=
    fun he => X.offTrace ((show D.vertex i = x from he) ▸ D.vertex_mem_trace i)
  rw [X.pathBit_of_avoids X _ i h, Drawing.vertexTransport]
  have he : movingDirectionPath (Path.refl x) (D.vertex i) h = Path.refl _ := Path.ext rfl
  rw [he]
  have hzero : angleIncrement (Path.refl _) (X.lifts i) (X.lifts i) = 0 :=
    angleIncrement_eq_of_angleChange _ _ _ (by simp [Circle.angleChange_refl])
  rw [hzero, Int.cast_zero]

theorem bit_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hv : a.val = 0 ∨ a.val = 1 := by have := ZMod.val_lt a; omega
  rcases hv with hv | hv
  · exact Or.inl (ZMod.val_injective 2 (hv.trans ZMod.val_zero.symm))
  · exact Or.inr (ZMod.val_injective 2 (hv.trans (ZMod.val_one 2).symm))

/-- Indices retained by both labelings and by the geometric neighborhood. -/
def commonIndices (X : D.Viewpoint q x) (Y : D.Viewpoint q y)
    (excluded : Finset (Fin (N + 1))) : Finset (Fin (N + 1)) :=
  univ \ ((X.labels.removed ∪ Y.labels.removed) ∪ excluded)

theorem mem_commonIndices (X : D.Viewpoint q x) (Y : D.Viewpoint q y)
    (excluded : Finset (Fin (N + 1))) (i : Fin (N + 1)) :
    i ∈ X.commonIndices Y excluded ↔ i ∉ X.labels.removed ∧ i ∉ Y.labels.removed ∧ i ∉ excluded := by
  simp [commonIndices, not_or]

theorem commonIndices_card_lower (X : D.Viewpoint q x) (Y : D.Viewpoint q y)
    (excluded : Finset (Fin (N + 1))) (hN : N + 1 = 3 * q) (hq : 2 ≤ q)
    (ho : excluded.card ≤ 1) :
    q + 1 + (1 - excluded.card) + X.budget + Y.budget ≤ (X.commonIndices Y excluded).card := by
  have h₁ := X.removed_add_budget
  have h₂ := Y.removed_add_budget
  have hc := card_sdiff_add_card_eq_card
    (subset_univ ((X.labels.removed ∪ Y.labels.removed) ∪ excluded))
  rw [card_univ, Fintype.card_fin] at hc
  have hu := card_union_le (X.labels.removed ∪ Y.labels.removed) excluded
  have hv := card_union_le X.labels.removed Y.labels.removed
  change (X.commonIndices Y excluded).card + _ = _ at hc
  omega

/-- In a local region, one parity occurs with at most half the combined unused deletion budget
as exceptions, among the indices retained by both labelings and the region. -/
theorem exists_pathBit_majority (X : D.Viewpoint q x) (Y : D.Viewpoint q y)
    (hN : N + 1 = 3 * q) (hq : 2 ≤ q) {U : Set ℂ} (L : D.LocalRegion U)
    (η : Path x y) (hη : ∀ t, η t ∈ U) :
    ∃ k : ZMod 2, 2 * ((X.commonIndices Y L.omitted).filter
      (fun i => X.pathBit Y η i ≠ k)).card ≤ X.budget + Y.budget := by
  classical
  let W := X.commonIndices Y L.omitted
  let bit (i : Fin (N + 1)) := X.pathBit Y η i
  let color (i : Fin (N + 1)) := decide (bit i = 1)
  have hW₁ : W ⊆ univ \ X.labels.removed := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _, ((X.mem_commonIndices Y _ i).mp hi).1⟩
  have hW₂ : W ⊆ univ \ Y.labels.removed := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _, ((X.mem_commonIndices Y _ i).mp hi).2.1⟩
  have hMax : W.card ≤ 3 * q := by
    have h := card_le_univ W
    rw [Fintype.card_fin] at h
    omega
  have hb₁ : X.budget ≤ q - 1 := Nat.sub_le ..
  have hb₂ : Y.budget ≤ q - 1 := Nat.sub_le ..
  have hDist (i) (hi : i ∈ W) :
      (W.filter (fun j => color j ≠ color i ∧ X.labels.label j ≠ X.labels.label i ∧
        Y.labels.label j ≠ Y.labels.label i)).card ≤ 1 - L.omitted.card := by
    have hi' := (X.mem_commonIndices Y _ i).mp hi
    apply le_trans (Finset.card_le_card ?_) (L.card_neighbors i hi'.2.2)
    intro j hj
    obtain ⟨hjw,hcol,hX,hY⟩ := mem_filter.mp hj
    have hj' := (X.mem_commonIndices Y _ j).mp hjw
    unfold Drawing.regionNeighbors
    refine mem_filter.mpr ⟨mem_univ _,hj'.2.2, fun he => hcol (congrArg color he),?_⟩
    by_contra! hDisj
    have hNonX : (D.edgeLabel X.offTrace X.lifts).label i j = 0 := by
      rcases bit_eq_zero_or_one ((D.edgeLabel X.offTrace X.lifts).label i j) with h | h
      · exact h
      · exact (hX (X.labels.edge_compatible i j hi'.1 hj'.1 h).symm).elim
    have hNonY : (D.edgeLabel Y.offTrace Y.lifts).label i j = 0 := by
      rcases bit_eq_zero_or_one ((D.edgeLabel Y.offTrace Y.lifts).label i j) with h | h
      · exact h
      · exact (hY (Y.labels.edge_compatible i j hi'.2.1 hj'.2.1 h).symm).elim
    have hd (s t) : D.edge i j s ≠ η t := fun h => hDisj s (h ▸ hη t)
    have hSum := D.vertexTransport_square X.offTrace Y.offTrace η X.lifts Y.lifts i j hd
    change _ + _ = (D.edgeLabel X.offTrace X.lifts).label i j +
      (D.edgeLabel Y.offTrace Y.lifts).label i j at hSum
    rw [hNonX, hNonY, add_zero, ← X.pathBit_of_avoids Y η i, ← X.pathBit_of_avoids Y η j] at hSum
    have hEq : bit j = bit i := by
      have hn := (eq_neg_of_add_eq_zero_left hSum).symm
      simpa only [ZMod.neg_eq_self_mod_two] using hn
    exact hcol (congrArg (fun a : ZMod 2 => decide (a = 1)) hEq)
  obtain ⟨k,hk⟩ := exists_majority_color X.labels.label Y.labels.label color W
    hq hb₁ hb₂ (Nat.sub_le ..) (X.commonIndices_card_lower Y L.omitted hN hq L.card_omitted)
    hMax (X.labels.deficit_on hW₁) (Y.labels.deficit_on hW₂)
    (X.labels.card_fiber_le hW₁) (Y.labels.card_fiber_le hW₂) hDist
  cases k
  · refine ⟨0,?_⟩
    change 2 * (W.filter (fun i => bit i ≠ 0)).card ≤ _
    have he : W.filter (fun i => bit i ≠ 0) = W.filter (fun i => color i ≠ false) := by
      ext i
      rcases bit_eq_zero_or_one (bit i) with h | h <;> simp [color, h]
    rw [he]
    exact hk
  · refine ⟨1,?_⟩
    simpa [color,bit] using hk

end Drawing.Viewpoint

end

end BeyondPrimePowers.Birch
