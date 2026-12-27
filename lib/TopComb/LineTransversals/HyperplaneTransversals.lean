module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Hyperplanes that meet a set, and lines in the plane

A hyperplane transversal of a family of sets is a hyperplane that meets all of the sets. If every
set `S` is replaced by the set `hyperplaneTransversals S` of the hyperplanes that meet `S`, then the
statements on hyperplane transversals become statements on common points.

## Main definitions

* `TopComb.LineTransversals.hyperplaneTransversals S`: the set of the hyperplanes that meet `S`. A
  hyperplane is an affine subspace whose direction has codimension one; in the plane it is a line.
* `TopComb.LineTransversals.graphLine a b`, `TopComb.LineTransversals.verticalLine c`: the lines
  `y = a x + b` and `x = c` in `ℝ × ℝ`.

## Main results

* `TopComb.LineTransversals.map_mem_hyperplaneTransversals_iff`: the behaviour under linear
  equivalences.
* `TopComb.LineTransversals.exists_eq_graphLine_or_verticalLine`: every line in `ℝ × ℝ` has one of
  the two forms.
* `TopComb.LineTransversals.exists_mem_hyperplaneTransversals`: a nonempty set in a space of
  positive dimension is met by some hyperplane.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 10.6.
-/

@[expose] public section

noncomputable section

open Module Set

namespace TopComb.LineTransversals

section General

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The hyperplanes that meet the set `S`. In the plane these are the lines that meet `S`. -/
def hyperplaneTransversals (S : Set E) : Set (AffineSubspace ℝ E) :=
  {H | finrank ℝ H.direction + 1 = finrank ℝ E ∧ ((H : Set E) ∩ S).Nonempty}

variable {S T : Set E} {H : AffineSubspace ℝ E}

theorem mem_hyperplaneTransversals : H ∈ hyperplaneTransversals S ↔
    finrank ℝ H.direction + 1 = finrank ℝ E ∧ ((H : Set E) ∩ S).Nonempty := Iff.rfl

/-- In the plane the hyperplanes are the lines. -/
theorem mem_hyperplaneTransversals_plane (hE : finrank ℝ E = 2) :
    H ∈ hyperplaneTransversals S ↔
      finrank ℝ H.direction = 1 ∧ ((H : Set E) ∩ S).Nonempty := by
  rw [mem_hyperplaneTransversals, hE]
  exact and_congr_left' (by omega)

theorem hyperplaneTransversals_mono (h : S ⊆ T) :
    hyperplaneTransversals S ⊆ hyperplaneTransversals T := fun _ hH =>
  ⟨hH.1, hH.2.mono (inter_subset_inter_right _ h)⟩

/-- The hyperplanes that meet the image of `S` under a linear equivalence are the images of the
hyperplanes that meet `S`. -/
theorem map_mem_hyperplaneTransversals_iff (e : E ≃ₗ[ℝ] F) :
    H.map (e.toLinearMap.toAffineMap) ∈ hyperplaneTransversals (e '' S) ↔
      H ∈ hyperplaneTransversals S := by
  refine and_congr ?_ ?_
  · rw [AffineSubspace.map_direction, ← e.finrank_eq]
    change finrank ℝ (H.direction.map e.toLinearMap) + 1 = _ ↔ _
    rw [LinearEquiv.finrank_map_eq]
  · rw [AffineSubspace.coe_map]
    change ((e '' (H : Set E)) ∩ e '' S).Nonempty ↔ _
    rw [← image_inter e.injective, image_nonempty]

/-- Every hyperplane is the image of a hyperplane under a given linear equivalence. -/
theorem exists_map_eq (e : E ≃ₗ[ℝ] F) (H : AffineSubspace ℝ F) :
    ∃ H' : AffineSubspace ℝ E, H'.map (e.toLinearMap.toAffineMap) = H := by
  refine ⟨H.map e.symm.toLinearMap.toAffineMap, ?_⟩
  rw [AffineSubspace.map_map]
  convert AffineSubspace.map_id H
  ext x
  simp

/-- A nonempty set in a space of positive dimension is met by some hyperplane. -/
theorem exists_mem_hyperplaneTransversals (hE : 0 < finrank ℝ E)
    (hS : S.Nonempty) : (hyperplaneTransversals S).Nonempty := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := E)
    (n := finrank ℝ E - 1) (Nat.sub_le _ _)
  refine ⟨AffineSubspace.mk' x (Submodule.span ℝ (range f)), ?_, x,
    AffineSubspace.self_mem_mk' x _, hx⟩
  rw [AffineSubspace.direction_mk', finrank_span_eq_card hf, Fintype.card_fin]
  omega

end General

/-! ### Lines in the plane -/

/-- The line `y = a x + b`. -/
def graphLine (a b : ℝ) : AffineSubspace ℝ (ℝ × ℝ) :=
  AffineSubspace.mk' (0, b) (ℝ ∙ ((1, a) : ℝ × ℝ))

/-- The line `x = c`. -/
def verticalLine (c : ℝ) : AffineSubspace ℝ (ℝ × ℝ) :=
  AffineSubspace.mk' (c, 0) (ℝ ∙ ((0, 1) : ℝ × ℝ))

variable {a b c : ℝ} {p : ℝ × ℝ} {S : Set (ℝ × ℝ)}

@[simp]
theorem mem_graphLine : p ∈ graphLine a b ↔ p.2 = a * p.1 + b := by
  rw [graphLine, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    have h1 := congrArg Prod.fst ht
    have h2 := congrArg Prod.snd ht
    simp at h1 h2
    rw [h1] at h2
    linarith
  · intro h
    exact ⟨p.1, by ext <;> simp [h, mul_comm]⟩

@[simp]
theorem mem_verticalLine : p ∈ verticalLine c ↔ p.1 = c := by
  rw [verticalLine, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    have h1 := congrArg Prod.fst ht
    simp at h1
    linarith
  · intro h
    exact ⟨p.2, by ext <;> simp [h]⟩

theorem finrank_direction_graphLine : finrank ℝ (graphLine a b).direction = 1 := by
  rw [graphLine, AffineSubspace.direction_mk']
  exact finrank_span_singleton (by simp)

theorem finrank_direction_verticalLine : finrank ℝ (verticalLine c).direction = 1 := by
  rw [verticalLine, AffineSubspace.direction_mk']
  exact finrank_span_singleton (by simp)

private theorem finrank_plane : finrank ℝ (ℝ × ℝ) = 2 := by simp

theorem graphLine_mem_hyperplaneTransversals :
    graphLine a b ∈ hyperplaneTransversals S ↔ ∃ p ∈ S, p.2 = a * p.1 + b := by
  rw [mem_hyperplaneTransversals_plane finrank_plane]
  refine ⟨fun h => ?_, fun ⟨p, hp, h⟩ => ⟨finrank_direction_graphLine, p, mem_graphLine.2 h, hp⟩⟩
  obtain ⟨p, hp, hpS⟩ := h.2
  exact ⟨p, hpS, mem_graphLine.1 hp⟩

theorem verticalLine_mem_hyperplaneTransversals :
    verticalLine c ∈ hyperplaneTransversals S ↔ ∃ p ∈ S, p.1 = c := by
  rw [mem_hyperplaneTransversals_plane finrank_plane]
  refine ⟨fun h => ?_, fun ⟨p, hp, h⟩ =>
    ⟨finrank_direction_verticalLine, p, mem_verticalLine.2 h, hp⟩⟩
  obtain ⟨p, hp, hpS⟩ := h.2
  exact ⟨p, hpS, mem_verticalLine.1 hp⟩

/-- Every line in the plane has one of the two forms `y = a x + b` and `x = c`. -/
theorem exists_eq_graphLine_or_verticalLine {ℓ : AffineSubspace ℝ (ℝ × ℝ)}
    (h : finrank ℝ ℓ.direction = 1) : (∃ a b, ℓ = graphLine a b) ∨ ∃ c, ℓ = verticalLine c := by
  have hne : (ℓ : Set (ℝ × ℝ)).Nonempty := by
    rw [AffineSubspace.nonempty_iff_ne_bot]
    rintro rfl
    rw [AffineSubspace.direction_bot, finrank_bot] at h
    exact zero_ne_one h
  obtain ⟨p, hp⟩ := hne
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 h
  have hdir : ∀ w, w ∈ ℓ.direction ↔ ∃ t : ℝ, t • (v : ℝ × ℝ) = w := fun w =>
    ⟨fun hw => (hspan ⟨w, hw⟩).imp fun t ht => congrArg Subtype.val ht,
      fun ⟨t, ht⟩ => ht ▸ ℓ.direction.smul_mem t v.2⟩
  have hv0 : (v : ℝ × ℝ) ≠ 0 := fun h0 => hv (Subtype.ext h0)
  have hmem : ∀ q, q ∈ ℓ ↔ ∃ t : ℝ, t • (v : ℝ × ℝ) = q - p := fun q => by
    rw [← hdir, ← vsub_eq_sub, AffineSubspace.vsub_right_mem_direction_iff_mem hp]
  obtain ⟨⟨v1, v2⟩, hvmem⟩ := v
  by_cases h1 : v1 = 0
  · subst h1
    have h2 : v2 ≠ 0 := fun h2 => hv0 (by simp [h2])
    refine .inr ⟨p.1, ?_⟩
    ext q
    rw [hmem, mem_verticalLine]
    constructor
    · rintro ⟨t, ht⟩
      have := congrArg Prod.fst ht
      simp at this
      linarith
    · intro hq
      refine ⟨(q.2 - p.2) / v2, ?_⟩
      ext
      · simp [hq]
      · simp [h2]
  · refine .inl ⟨v2 / v1, p.2 - v2 / v1 * p.1, ?_⟩
    ext q
    rw [hmem, mem_graphLine]
    constructor
    · rintro ⟨t, ht⟩
      have h3 := congrArg Prod.fst ht
      have h4 := congrArg Prod.snd ht
      simp at h3 h4
      have h5 : q.1 = p.1 + t * v1 := by linarith
      have h6 : q.2 = p.2 + t * v2 := by linarith
      rw [h5, h6]
      field_simp
      ring
    · intro hq
      refine ⟨(q.1 - p.1) / v1, ?_⟩
      ext
      · simp [h1]
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.snd_sub]
        rw [hq]
        ring

end TopComb.LineTransversals
