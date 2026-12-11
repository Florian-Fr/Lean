module

public import TopComb.MW.GenPos.PushOneAnnulus
public import TopComb.MW.GenPos.PushOneSetup

@[expose] public section

/-!
# Tools for the construction of the push-off annulus

* `TopComb.MW.PushOne.mem_of_lineMap_mem` (peeling): an affine subspace containing `v` and a point
  `lineMap v z κ` with `κ ≠ 0` contains `z`.
* `TopComb.MW.PushOne.radial`: the radial projection from a vertex `v` of a simplex of a point with
  positive barycentric coordinates lands on the opposite face, scaling the other coordinates by
  `κ = 1 / (1 - λ_v) ≥ 1`.
* `TopComb.MW.PushOne.tri_avoid`: a triangle `[m, q, p]` meets an affine subspace `Q` only at `m` when
  `q ∉ Q ⊔ {m}` and `p ∉ Q ⊔ aff {m, q}`.
* `TopComb.MW.PushOne.centroid_coord`: the barycentre of a simplex has all coordinates `1 / card`.
-/

noncomputable section

open Set Metric Module Geometry TopComb TopComb.RegNbhd

namespace TopComb.MW

namespace PushOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Peeling.** -/
theorem mem_of_lineMap_mem {A : AffineSubspace ℝ E} {v z : E} {κ : ℝ} (hv : v ∈ A)
    (h : AffineMap.lineMap v z κ ∈ A) (hκ : κ ≠ 0) : z ∈ A := by
  have : z = AffineMap.lineMap v (AffineMap.lineMap v z κ) κ⁻¹ := by
    simp only [AffineMap.lineMap_apply_module]
    match_scalars
    · field_simp
    · field_simp; ring
  rw [this]
  exact AffineMap.lineMap_mem _ hv h

/-- A triangle meets an affine subspace only at its first vertex, under genericity. -/
theorem tri_avoid {Q : AffineSubspace ℝ E} {m q p : E} (hq : q ∉ Q ⊔ affineSpan ℝ {m})
    (hp : p ∉ Q ⊔ affineSpan ℝ {m, q}) {y : E} (hy : y ∈ convexHull ℝ ({m, q, p} : Set E))
    (hyQ : y ∈ Q) : y = m := by
  obtain ⟨x, hx, α, hα, rfl⟩ := mem_triangle_cone hy
  rcases hα.1.eq_or_lt with h0 | h0
  · rw [← h0, AffineMap.lineMap_apply_zero]
  exfalso
  set A := Q ⊔ affineSpan ℝ {m}
  have hmA : m ∈ A := le_sup_right (a := Q) (mem_affineSpan ℝ (mem_singleton m))
  have hxA : x ∈ A := mem_of_lineMap_mem hmA (le_sup_left (b := affineSpan ℝ {m}) hyQ) h0.ne'
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨κ, hκ, rfl⟩ := hx
  have hAle : A ≤ Q ⊔ affineSpan ℝ {m, q} :=
    sup_le_sup_left (affineSpan_mono ℝ (by simp)) Q
  rcases hκ.1.eq_or_lt with hκ0 | hκ0
  · rw [← hκ0, AffineMap.lineMap_apply_zero] at hxA; exact hq hxA
  · exact hp (mem_of_lineMap_mem (le_sup_right (a := Q) (subset_affineSpan ℝ _ (by simp)))
      (hAle hxA) hκ0.ne')

variable {ρ : Finset E} (hρ : AffineIndependent ℝ ((↑) : ρ → E))

/-- **The radial projection** to the face opposite `v`. -/
theorem radial [DecidableEq E] {v : E} (hv : v ∈ ρ) {z : E} (hz : z ∈ affineSpan ℝ (ρ : Set E))
    (hpos : ∀ j, 0 < simplexCoord hρ j z) (h2 : ∃ j : ρ, (j : E) ≠ v) :
    ∃ κ, 1 ≤ κ ∧ AffineMap.lineMap v z κ ∈ convexHull ℝ ((ρ.erase v : Finset E) : Set E) ∧
      ∀ j : ρ, (j : E) ≠ v → simplexCoord hρ j (AffineMap.lineMap v z κ) = κ * simplexCoord hρ j z := by
  obtain ⟨hsum, -⟩ := eq_affineCombination_simplexCoord hρ hz
  set lv := simplexCoord hρ ⟨v, hv⟩ z
  obtain ⟨j0, hj0⟩ := h2
  have hlt : lv < 1 := by
    have hj0' : j0 ≠ ⟨v, hv⟩ := fun h => hj0 (by rw [h])
    have := Finset.add_le_sum (f := fun j => simplexCoord hρ j z) (s := Finset.univ)
      (fun j _ => (hpos j).le) (Finset.mem_univ ⟨v, hv⟩) (Finset.mem_univ j0) hj0'.symm
    rw [hsum] at this
    linarith [hpos j0]
  set κ := 1 / (1 - lv)
  have hκ1 : 1 ≤ κ := by rw [le_div_iff₀ (by linarith)]; linarith [hpos ⟨v, hv⟩]
  have hcoord : ∀ j : ρ, (j : E) ≠ v →
      simplexCoord hρ j (AffineMap.lineMap v z κ) = κ * simplexCoord hρ j z := fun j hj => by
    have h0 : simplexCoord hρ j v = simplexCoord hρ j ((⟨v, hv⟩ : ρ) : E) := rfl
    rw [simplexCoord_lineMap, h0, simplexCoord_ne hρ (show j ≠ (⟨v, hv⟩ : ρ) from fun h => hj (by
      rw [h]))]
    ring
  have hcv : simplexCoord hρ ⟨v, hv⟩ (AffineMap.lineMap v z κ) = 0 := by
    rw [simplexCoord_lineMap, simplexCoord_self]
    simp only [κ]
    field_simp [show (1 : ℝ) - lv ≠ 0 by linarith]
    ring
  have hmem : AffineMap.lineMap v z κ ∈ convexHull ℝ (ρ : Set E) := by
    rw [mem_convexHull_iff_simplexCoord hρ]
    refine ⟨AffineMap.lineMap_mem _ (subset_affineSpan ℝ _ hv) hz, fun j => ?_⟩
    by_cases hj : (j : E) = v
    · have : j = ⟨v, hv⟩ := Subtype.ext hj
      rw [this, hcv]
    · rw [hcoord j hj]; exact mul_nonneg (by linarith) (hpos j).le
  exact ⟨κ, hκ1, mem_convexHull_erase_of_simplexCoord_eq_zero hρ hmem hcv, hcoord⟩

/-- **The barycentre** has all coordinates equal. -/
theorem centroid_coord (hne : ρ.Nonempty) :
    ∃ c ∈ affineSpan ℝ (ρ : Set E), ∀ j, simplexCoord hρ j c = 1 / ρ.card := by
  have hw : ∑ _j : ρ, (1 / ρ.card : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.2 hne.card_pos.ne']
  refine ⟨Finset.univ.affineCombination ℝ ((↑) : ρ → E) (fun _ => 1 / ρ.card), ?_,
    fun j => simplexCoord_affineCombination hρ _ hw j⟩
  have := affineCombination_mem_affineSpan (s := Finset.univ) hw ((↑) : ρ → E)
  rwa [range_coe_finset] at this


section Dim

variable [FiniteDimensional ℝ E]

theorem finrank_sup_insert_le (Q : AffineSubspace ℝ E) (a : E) (S : Set E) :
    finrank ℝ (Q ⊔ affineSpan ℝ (insert a S)).direction ≤
      finrank ℝ (Q ⊔ affineSpan ℝ S).direction + 1 := by
  rw [show insert a S = {a} ∪ S from rfl, AffineSubspace.span_union, sup_comm (affineSpan ℝ {a}),
    ← sup_assoc]
  exact SpherePath.finrank_sup_affineSpan_singleton_le _ a

theorem finrank_sup_pair_le (Q : AffineSubspace ℝ E) (a b : E) :
    finrank ℝ (Q ⊔ affineSpan ℝ {a, b}).direction ≤ finrank ℝ Q.direction + 2 := by
  have h1 := finrank_sup_insert_le Q a {b}
  have h2 := SpherePath.finrank_sup_affineSpan_singleton_le Q b
  omega

theorem finrank_span3_le (a b c : E) : finrank ℝ (affineSpan ℝ {a, b, c}).direction ≤ 2 := by
  have h := finrank_sup_insert_le (⊥ : AffineSubspace ℝ E) a {b, c}
  have h2 := finrank_sup_insert_le (⊥ : AffineSubspace ℝ E) b {c}
  rw [bot_sup_eq, bot_sup_eq] at h
  rw [bot_sup_eq, bot_sup_eq] at h2
  have h3 : finrank ℝ (affineSpan ℝ ({c} : Set E)).direction = 0 := by
    rw [direction_affineSpan, vectorSpan_singleton, finrank_bot]
  omega

theorem finrank_span4_le (a b c d : E) :
    finrank ℝ (affineSpan ℝ {a, b, c, d}).direction ≤ 3 := by
  have h := finrank_sup_insert_le (⊥ : AffineSubspace ℝ E) a {b, c, d}
  have h2 := finrank_span3_le b c d
  rw [bot_sup_eq, bot_sup_eq] at h
  omega

end Dim

end PushOne

end TopComb.MW
