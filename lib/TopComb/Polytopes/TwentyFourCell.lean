module

public import TopComb.Polytopes.CentralSymmetry
public import TopComb.Polytopes.Crosspolytopes
public import TopComb.Polytopes.FacetInequalities
public import TopComb.Polytopes.ZonotopeCells

/-!
# The 24-cell

The 24-cell is the polytope of the points `x` in `ℝ⁴` with `|x i| ≤ 1` for all `i` and
`∑ i, |x i| ≤ 2`.

* `Polytopes.twentyFourCell_eq_convexHull`, `Polytopes.extremePoints_twentyFourCell`: its vertices
  are the 24 vectors with two coordinates `± 1` and two coordinates `0`.
* `Polytopes.ncard_facets_twentyFourCell`: it has 24 facets.
* `Polytopes.exists_octahedron_of_isFacet`: every facet is a regular octahedron, that is, the image
  of the octahedron `|y 0| + |y 1| + |y 2| ≤ 1` under an affine map that preserves Euclidean
  distances.
* `Polytopes.isCentrallySymmetric_of_isFacet_twentyFourCell`: so every facet is centrally symmetric.
* `Polytopes.twentyFourCell_ne_zonotopeCell`: **the 24-cell is not a zonotope**, since it has a
  triangle as a face.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, p. 201.
* H. S. M. Coxeter, *Regular Polytopes*, third edition, Dover, 1973, Section 8.2.
-/

@[expose] public section

open Set Module Convex

namespace TopComb.Polytopes

/-- The **24-cell**: the points of `ℝ⁴` with `|x i| ≤ 1` for all `i` and `∑ i, |x i| ≤ 2`. -/
def twentyFourCell : Set (Fin 4 → ℝ) := {x | (∀ i, |x i| ≤ 1) ∧ ∑ i, |x i| ≤ 2}

/-- The sign vectors with two nonzero entries. They are the vertices of the 24-cell. -/
def twentyFourCellSigns : Finset (Fin 4 → SignType) :=
  Finset.univ.filter fun σ => (Finset.univ.filter fun i => σ i ≠ 0).card = 2

theorem card_twentyFourCellSigns : twentyFourCellSigns.card = 24 := by decide +kernel

/-! ### The vertices -/

section Vertices

variable {σ : Fin 4 → SignType} {x : Fin 4 → ℝ}

private theorem abs_coe_sign (s : SignType) : |(s : ℝ)| = if s ≠ 0 then 1 else 0 := by
  rcases SignType.trichotomy s with rfl | rfl | rfl <;> simp

private theorem coe_mul_self_sign (s : SignType) : (s : ℝ) * s = |(s : ℝ)| := by
  rcases SignType.trichotomy s with rfl | rfl | rfl <;> simp

private theorem sum_abs_sign (h : σ ∈ twentyFourCellSigns) : ∑ i, |(σ i : ℝ)| = 2 := by
  simp only [abs_coe_sign]
  rw [Finset.sum_boole, (Finset.mem_filter.1 h).2]
  norm_num

theorem mem_twentyFourCell_of_mem_signs (h : σ ∈ twentyFourCellSigns) :
    (fun i => (σ i : ℝ)) ∈ twentyFourCell :=
  ⟨fun i => abs_le.2 (coe_signType_mem (σ i)), (sum_abs_sign h).le⟩

theorem convex_twentyFourCell : Convex ℝ twentyFourCell := by
  intro x hx y hy a b ha hb hab
  have key : ∀ i, |(a • x + b • y) i| ≤ a * |x i| + b * |y i| := fun i => by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine ⟨fun i => (key i).trans ?_, (Finset.sum_le_sum fun i _ => key i).trans ?_⟩
  · nlinarith [hx.1 i, hy.1 i]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

/-- A linear form on the 24-cell is bounded by the sum of its two largest coefficients. -/
private theorem exists_sign_ge (f : Fin 4 → ℝ) (hx : x ∈ twentyFourCell) :
    ∃ σ ∈ twentyFourCellSigns, ∑ i, f i * x i ≤ ∑ i, f i * σ i := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |f i|) ⟨0, Finset.mem_univ _⟩
  obtain ⟨l, hl, hlmax⟩ := Finset.exists_max_image (Finset.univ.erase k) (fun i => |f i|)
    (Finset.card_pos.1 (by simp))
  have hlk : l ≠ k := Finset.ne_of_mem_erase hl
  let s : ℝ → SignType := fun a => if 0 ≤ a then 1 else -1
  have hs : ∀ a : ℝ, s a ≠ 0 ∧ a * (s a : ℝ) = |a| := fun a => by
    by_cases ha : 0 ≤ a
    · simp [s, ha, abs_of_nonneg ha]
    · simp [s, ha, abs_of_neg (not_le.1 ha)]
  refine ⟨fun i => if i = k ∨ i = l then s (f i) else 0, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h1 : (Finset.univ.filter fun i => (if i = k ∨ i = l then s (f i) else 0) ≠ 0) =
        {k, l} := by
      ext i
      by_cases hi : i = k ∨ i = l
      · simp [hi, (hs (f i)).1]
      · simp [hi]
    rw [h1, Finset.card_pair hlk.symm]
  · have h1 : ∑ i, f i * ((if i = k ∨ i = l then s (f i) else 0 : SignType) : ℝ) =
        |f k| + |f l| := by
      have h2 : ∀ i, f i * ((if i = k ∨ i = l then s (f i) else 0 : SignType) : ℝ) =
          if i ∈ ({k, l} : Finset (Fin 4)) then |f i| else 0 := fun i => by
        by_cases hi : i = k ∨ i = l
        · simp [hi, (hs (f i)).2]
        · simp [hi]
      simp only [h2]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hlk.symm]
    have h3 : ∀ i, f i * x i ≤ |f l| * |x i| + if i = k then |f k| - |f l| else 0 := by
      intro i
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      split_ifs with hi
      · subst hi
        nlinarith [hx.1 i, hk l (Finset.mem_univ l), abs_nonneg (x i)]
      · rw [add_zero]
        exact mul_le_mul_of_nonneg_right (hlmax i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩))
          (abs_nonneg _)
    rw [h1]
    refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ k,
      ite_eq_left (Finset.mem_univ k)]
    nlinarith [hx.2, abs_nonneg (f l)]

/-- **The 24-cell is the convex hull** of the 24 vectors with two coordinates `± 1` and two
coordinates `0`. -/
theorem twentyFourCell_eq_convexHull : twentyFourCell =
    convexHull ℝ ((fun (σ : Fin 4 → SignType) i => (σ i : ℝ)) '' twentyFourCellSigns) := by
  refine Subset.antisymm (fun x hx => ?_) (convexHull_min ?_ convex_twentyFourCell)
  · by_contra h
    have hfin : ((fun (σ : Fin 4 → SignType) i => (σ i : ℝ)) '' twentyFourCellSigns).Finite :=
      (Finset.finite_toSet _).image _
    obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed h
    have hφ : ∀ y : Fin 4 → ℝ, φ y = ∑ i, φ (Pi.single i 1) * y i := fun y => by
      conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (Pi.single i (y i) : Fin 4 → ℝ) = y i • Pi.single i 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
    obtain ⟨σ, hσ, h3⟩ := exists_sign_ge (fun i => φ (Pi.single i 1)) hx
    have h4 := h1 _ (subset_convexHull ℝ _ ⟨σ, hσ, rfl⟩)
    rw [hφ] at h2 h4
    exact (h2.trans_le h3).not_gt h4
  · rintro _ ⟨σ, hσ, rfl⟩
    exact mem_twentyFourCell_of_mem_signs hσ

theorem isPolytope_twentyFourCell : IsPolytope twentyFourCell := by
  classical
  refine ⟨twentyFourCellSigns.image fun σ i => (σ i : ℝ), ?_⟩
  rw [twentyFourCell_eq_convexHull, Finset.coe_image]

/-- **The vertices of the 24-cell.** -/
theorem extremePoints_twentyFourCell : twentyFourCell.extremePoints ℝ =
    (fun (σ : Fin 4 → SignType) i => (σ i : ℝ)) '' twentyFourCellSigns := by
  refine Subset.antisymm ?_ ?_
  · rw [twentyFourCell_eq_convexHull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨σ, hσ, rfl⟩
    have hle : ∀ y ∈ twentyFourCell, ∀ i, (σ i : ℝ) * y i ≤ |(σ i : ℝ)| := fun y hy i => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hy.1 i)
    have h1 : ∀ y ∈ twentyFourCell, ∑ i, (σ i : ℝ) * y i = 2 → y = fun i => (σ i : ℝ) := by
      intro y hy h
      rw [← sum_abs_sign hσ, Finset.sum_eq_sum_iff_of_le fun i _ => hle y hy i] at h
      have h2 : ∀ i, σ i ≠ 0 → y i = σ i := fun i hi => by
        have h3 := h i (Finset.mem_univ i)
        rw [← coe_mul_self_sign] at h3
        refine mul_left_cancel₀ (fun h4 => ?_) h3
        rcases SignType.trichotomy (σ i) with h5 | h5 | h5
        · norm_num [h5] at h4
        · exact hi h5
        · norm_num [h5] at h4
      have h3 : ∀ i ∈ Finset.univ, |(σ i : ℝ)| ≤ |y i| := fun i _ => by
        by_cases hi : σ i = 0
        · rw [hi, SignType.coe_zero, abs_zero]
          exact abs_nonneg _
        · rw [h2 i hi]
      have h4 := (Finset.sum_eq_sum_iff_of_le h3).1
        ((Finset.sum_le_sum h3).antisymm (by rw [sum_abs_sign hσ]; exact hy.2))
      funext i
      by_cases hi : σ i = 0
      · have h5 := h4 i (Finset.mem_univ i)
        rw [hi, SignType.coe_zero, abs_zero] at h5
        rw [hi, SignType.coe_zero, abs_eq_zero.1 h5.symm]
      · exact h2 i hi
    refine mem_extremePoints_iff_left.2 ⟨mem_twentyFourCell_of_mem_signs hσ, ?_⟩
    rintro y hy w hw ⟨a, b, ha, hb, hab, h⟩
    refine h1 y hy ?_
    have h2 : ∀ y ∈ twentyFourCell, ∑ i, (σ i : ℝ) * y i ≤ 2 := fun y hy =>
      (Finset.sum_le_sum fun i _ => hle y hy i).trans (sum_abs_sign hσ).le
    have h3 : a * ∑ i, (σ i : ℝ) * y i + b * ∑ i, (σ i : ℝ) * w i = 2 := by
      rw [← sum_abs_sign hσ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4 : a * y i + b * w i = σ i := congrFun h i
      rw [← coe_mul_self_sign, ← h4]
      ring
    nlinarith [h2 y hy, h2 w hw]

theorem ncard_extremePoints_twentyFourCell : (twentyFourCell.extremePoints ℝ).ncard = 24 := by
  rw [extremePoints_twentyFourCell, ncard_image_of_injective, ncard_coe_finset,
    card_twentyFourCellSigns]
  intro σ τ h
  funext i
  have h1 : (σ i : ℝ) = τ i := congrFun h i
  rcases SignType.trichotomy (σ i) with h2 | h2 | h2 <;>
    rcases SignType.trichotomy (τ i) with h3 | h3 | h3 <;> rw [h2, h3] at h1 ⊢ <;> norm_num at h1

end Vertices

/-! ### The facets -/

section Facets

variable {x : Fin 4 → ℝ} {F : Set (Fin 4 → ℝ)}

/-- The index set of the facets of the 24-cell: a coordinate with a sign, or four signs. -/
abbrev TwentyFourCellIndex : Type := (Fin 4 × Bool) ⊕ (Fin 4 → Bool)

/-- The normal vectors of the facets: the vectors `± 2 e_i` and the vectors with entries `± 1`. The
24-cell is given by the inequalities `∑ j, normal t j * x j ≤ 2`. -/
def twentyFourCellNormal : TwentyFourCellIndex → Fin 4 → ℤ
  | .inl (i, b), j => if j = i then (if b then 2 else -2) else 0
  | .inr ε, j => if ε j then 1 else -1

theorem mem_twentyFourCell_iff :
    x ∈ twentyFourCell ↔ ∀ t, ∑ j, (twentyFourCellNormal t j : ℝ) * x j ≤ 2 := by
  constructor
  · rintro ⟨h1, h2⟩ (⟨i, b⟩ | ε)
    · rw [Finset.sum_eq_single i (fun j _ hj => by simp [twentyFourCellNormal, hj])
        fun h => absurd (Finset.mem_univ i) h]
      have := abs_le.1 (h1 i)
      cases b <;> simp only [twentyFourCellNormal, ite_true, ite_false, Bool.false_eq_true] <;>
        push_cast <;> linarith
    · refine (Finset.sum_le_sum fun j _ => ?_).trans h2
      have h3 := le_abs_self (x j)
      have h4 := neg_abs_le (x j)
      cases h : ε j <;> simp only [twentyFourCellNormal, h, ite_true, ite_false,
        Bool.false_eq_true] <;> push_cast <;> linarith
  · intro h
    refine ⟨fun i => abs_le.2 ⟨?_, ?_⟩, ?_⟩
    · have h1 := h (.inl (i, false))
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [twentyFourCellNormal, hj])
        fun h => absurd (Finset.mem_univ i) h] at h1
      simp only [twentyFourCellNormal, ite_true, ite_false, Bool.false_eq_true] at h1
      push_cast at h1
      linarith
    · have h1 := h (.inl (i, true))
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [twentyFourCellNormal, hj])
        fun h => absurd (Finset.mem_univ i) h] at h1
      simp only [twentyFourCellNormal, ite_true] at h1
      push_cast at h1
      linarith
    · refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_)
        (h (.inr fun j => decide (0 ≤ x j)))
      by_cases hj : 0 ≤ x j
      · simp [twentyFourCellNormal, hj, abs_of_nonneg hj]
      · simp [twentyFourCellNormal, hj, abs_of_neg (not_le.1 hj)]

/-- The affine functionals of the facets. -/
private noncomputable def facetFunctional (t : TwentyFourCellIndex) :
    (Fin 4 → ℝ) →ᴬ[ℝ] ℝ :=
  functionalSub (∑ j, (twentyFourCellNormal t j : ℝ) • ContinuousLinearMap.proj j) 2

private theorem facetFunctional_apply (t : TwentyFourCellIndex) (x : Fin 4 → ℝ) :
    facetFunctional t x = ∑ j, (twentyFourCellNormal t j : ℝ) * x j - 2 := by
  simp [facetFunctional]

private theorem twentyFourCell_eq : twentyFourCell = {x | x ∈ (⊤ : AffineSubspace ℝ (Fin 4 → ℝ)) ∧
    ∀ t, facetFunctional t x ≤ 0} := by
  ext x
  simp only [mem_twentyFourCell_iff, facetFunctional_apply, sub_nonpos, AffineSubspace.mem_top,
    true_and, Set.mem_ofPred_eq]

/-- Every normal vector is the largest one in its own direction. -/
private theorem normal_mul_lt : ∀ s t : TwentyFourCellIndex, s ≠ t →
    ∑ j, twentyFourCellNormal s j * twentyFourCellNormal t j < 4 := by
  decide +kernel

private theorem normal_mul_self : ∀ t : TwentyFourCellIndex,
    ∑ j, twentyFourCellNormal t j * twentyFourCellNormal t j = 4 := by
  decide +kernel

/-- **The facets of the 24-cell**: they are given by the 24 normal vectors. -/
theorem facets_twentyFourCell :
    (Function.Injective fun t => {x ∈ twentyFourCell |
      ∑ j, (twentyFourCellNormal t j : ℝ) * x j = 2}) ∧
    {F | IsFacet twentyFourCell F} = range fun t => {x ∈ twentyFourCell |
      ∑ j, (twentyFourCellNormal t j : ℝ) * x j = 2} := by
  have h := facets_eq_of_strict twentyFourCell_eq
    ⟨0, AffineSubspace.mem_top ℝ _ _, fun t => by simp [facetFunctional_apply]⟩ fun t => by
      have key : ∀ s, facetFunctional s (fun j => (twentyFourCellNormal t j : ℝ) / 2) =
          ((∑ j, twentyFourCellNormal s j * twentyFourCellNormal t j : ℤ) : ℝ) / 2 - 2 :=
        fun s => by
          rw [facetFunctional_apply, Int.cast_sum, Finset.sum_div]
          simp only [Int.cast_mul, mul_div_assoc]
      refine ⟨fun j => (twentyFourCellNormal t j : ℝ) / 2, AffineSubspace.mem_top ℝ _ _, ?_,
        fun s hs => ?_⟩
      · rw [key, normal_mul_self]
        norm_num
      · have h1 : ((∑ j, twentyFourCellNormal s j * twentyFourCellNormal t j : ℤ) : ℝ) < 4 := by
          exact_mod_cast normal_mul_lt s t hs
        rw [key]
        linarith
  simpa only [facetFunctional_apply, sub_eq_zero] using h

/-- The 24-cell has 24 facets. -/
theorem ncard_facets_twentyFourCell : {F | IsFacet twentyFourCell F}.ncard = 24 := by
  rw [facets_twentyFourCell.2, ← image_univ, ncard_image_of_injective _ facets_twentyFourCell.1,
    ncard_univ, Nat.card_eq_fintype_card]
  rfl

/-- The octahedron in the hyperplane `x i = ± 1`. -/
private noncomputable def octahedronMap₁ (i : Fin 4) (a : ℝ) : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) where
  toFun y := i.insertNth a y
  linear :=
    { toFun := fun y => i.insertNth (α := fun _ => ℝ) 0 y
      map_add' := fun y w => by
        refine i.forall_iff_succAbove.2 ⟨?_, fun j => ?_⟩ |> funext <;> simp
      map_smul' := fun c y => by
        refine i.forall_iff_succAbove.2 ⟨?_, fun j => ?_⟩ |> funext <;> simp }
  map_vadd' y w := by
    refine i.forall_iff_succAbove.2 ⟨?_, fun j => ?_⟩ |> funext <;> simp

/-- The matrix with the rows `(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`, `(-1, -1, 1)`. -/
private def tetrahedronMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1, 1, 1; 1, -1, -1; -1, 1, -1; -1, -1, 1]

/-- The octahedron in the hyperplane `∑ j, a j * x j = 2` for signs `a j`. -/
private noncomputable def octahedronMap₂ (a : Fin 4 → ℝ) : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ) where
  toFun y j := a j * (1 + tetrahedronMatrix.mulVec y j) / 2
  linear :=
    { toFun := fun y j => a j * tetrahedronMatrix.mulVec y j / 2
      map_add' := fun y w => by
        funext j
        rw [Matrix.mulVec_add]
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c y => by
        funext j
        rw [Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_vadd' y w := by
    funext j
    simp only [vadd_eq_add, Matrix.mulVec_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    ring

private theorem mulVec_apply (y : Fin 3 → ℝ) : tetrahedronMatrix.mulVec y =
    ![y 0 + y 1 + y 2, y 0 - y 1 - y 2, -y 0 + y 1 - y 2, -y 0 - y 1 + y 2] := by
  funext j
  fin_cases j <;>
    simp [tetrahedronMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private theorem abs_sum_three_le_one_iff {a b c : ℝ} : |a| + |b| + |c| ≤ 1 ↔
    |a + b + c| ≤ 1 ∧ |a - b - c| ≤ 1 ∧ |-a + b - c| ≤ 1 ∧ |-a - b + c| ≤ 1 := by
  constructor
  · intro h
    have := abs_le.1 (le_refl |a|)
    have := abs_le.1 (le_refl |b|)
    have := abs_le.1 (le_refl |c|)
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    rw [abs_le] at h1 h2 h3 h4
    rcases abs_cases a with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rcases abs_cases b with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
      rcases abs_cases c with ⟨hc, -⟩ | ⟨hc, -⟩ <;> rw [ha, hb, hc] <;> linarith

/-- **The facets of the 24-cell are regular octahedra**: every facet is the image of the octahedron
`|y 0| + |y 1| + |y 2| ≤ 1` under an affine map that preserves Euclidean distances (G. M. Ziegler,
*Lectures on Polytopes*, p. 201). -/
theorem exists_octahedron_of_isFacet (hF : IsFacet twentyFourCell F) :
    ∃ f : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ), F = f '' crosspolytope 3 ∧
      ∀ y w, ∑ j, (f y j - f w j) ^ 2 = ∑ k, (y k - w k) ^ 2 := by
  have hF' : F ∈ {F | IsFacet twentyFourCell F} := hF
  rw [facets_twentyFourCell.2] at hF'
  obtain ⟨(⟨i, b⟩ | ε), rfl⟩ := hF'
  · set a : ℝ := if b then 1 else -1 with ha
    have ha1 : |a| = 1 := by cases b <;> simp [ha]
    have hsum : ∀ x : Fin 4 → ℝ, ∑ j, (twentyFourCellNormal (.inl (i, b)) j : ℝ) * x j = 2 ↔
        x i = a := fun x => by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [twentyFourCellNormal, hj])
        fun h => absurd (Finset.mem_univ i) h]
      cases b <;> simp only [twentyFourCellNormal, ha, ite_true, ite_false, Bool.false_eq_true] <;>
        push_cast <;> constructor <;> intro h <;> linarith
    refine ⟨octahedronMap₁ i a, ?_, fun y w => ?_⟩
    · ext x
      simp only [Set.mem_ofPred_eq, hsum]
      constructor
      · rintro ⟨hx, h⟩
        refine ⟨fun j => x (i.succAbove j), ?_, ?_⟩
        · have h1 := hx.2
          rw [Fin.sum_univ_succAbove _ i, h, ha1] at h1
          exact mem_crosspolytope.2 (by linarith)
        · refine i.forall_iff_succAbove.2 ⟨?_, fun j => ?_⟩ |> funext <;> simp [octahedronMap₁, h]
      · rintro ⟨y, hy, rfl⟩
        have h1 : octahedronMap₁ i a y i = a := by simp [octahedronMap₁]
        have h2 : ∀ j, octahedronMap₁ i a y (i.succAbove j) = y j := fun j => by
          simp [octahedronMap₁]
        have hy' : ∑ j, |y j| ≤ 1 := hy
        refine ⟨⟨i.forall_iff_succAbove.2 ⟨by rw [h1, ha1], fun j => ?_⟩, ?_⟩, h1⟩
        · rw [h2]
          exact (Finset.single_le_sum (f := fun j => |y j|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ j)).trans hy'
        · rw [Fin.sum_univ_succAbove _ i, h1, ha1]
          simp only [h2]
          linarith
    · rw [Fin.sum_univ_succAbove _ i]
      simp [octahedronMap₁]
  · set a : Fin 4 → ℝ := fun j => if ε j then 1 else -1 with ha
    have ha1 : ∀ j, a j * a j = 1 := fun j => by cases h : ε j <;> simp [ha, h]
    have habs : ∀ j, |a j| = 1 := fun j => by cases h : ε j <;> simp [ha, h]
    have hN : ∀ j, (twentyFourCellNormal (.inr ε) j : ℝ) = a j := fun j => by
      cases h : ε j <;> simp [twentyFourCellNormal, ha, h]
    refine ⟨octahedronMap₂ a, ?_, fun y w => ?_⟩
    · ext x
      simp only [Set.mem_ofPred_eq, hN]
      constructor
      · rintro ⟨hx, h⟩
        have h1 : ∀ j ∈ Finset.univ, a j * x j ≤ |x j| := fun j _ =>
          (le_abs_self _).trans (by rw [abs_mul, habs, one_mul])
        have h2 := (Finset.sum_eq_sum_iff_of_le h1).1
          ((Finset.sum_le_sum h1).antisymm (hx.2.trans h.ge))
        have h3 : ∀ j, 0 ≤ a j * x j ∧ a j * x j ≤ 1 := fun j => by
          rw [h2 j (Finset.mem_univ j)]
          exact ⟨abs_nonneg _, hx.1 j⟩
        rw [Fin.sum_univ_four] at h
        refine ⟨![a 0 * x 0 + a 1 * x 1 - 1, a 0 * x 0 + a 2 * x 2 - 1, a 0 * x 0 + a 3 * x 3 - 1],
          ?_, ?_⟩
        · rw [mem_crosspolytope, Fin.sum_univ_three]
          change |a 0 * x 0 + a 1 * x 1 - 1| + |a 0 * x 0 + a 2 * x 2 - 1| +
            |a 0 * x 0 + a 3 * x 3 - 1| ≤ 1
          have h4 := h3 0
          have h5 := h3 1
          have h6 := h3 2
          have h7 := h3 3
          rw [abs_sum_three_le_one_iff]
          refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
            linarith
        · have h4 : ∀ j r, r = 2 * (a j * x j) - 1 → a j * (1 + r) / 2 = x j := fun j r hr => by
            rw [hr]
            linear_combination x j * ha1 j
          funext j
          change a j * (1 + tetrahedronMatrix.mulVec _ j) / 2 = x j
          refine h4 j _ ?_
          rw [mulVec_apply]
          fin_cases j <;> simp <;> linarith
      · rintro ⟨y, hy, rfl⟩
        have hy' : |y 0| + |y 1| + |y 2| ≤ 1 := by
          rw [← Fin.sum_univ_three fun j => |y j|]
          exact hy
        obtain ⟨h1, h2, h3, h4⟩ := abs_sum_three_le_one_iff.1 hy'
        have h5 : ∀ j, |tetrahedronMatrix.mulVec y j| ≤ 1 := fun j => by
          rw [mulVec_apply]
          fin_cases j
          exacts [h1, h2, h3, h4]
        have h6 : ∀ j, |octahedronMap₂ a y j| = (1 + tetrahedronMatrix.mulVec y j) / 2 :=
          fun j => by
            change |a j * (1 + tetrahedronMatrix.mulVec y j) / 2| = _
            have := abs_le.1 (h5 j)
            rw [mul_div_assoc, abs_mul, habs, one_mul, abs_of_nonneg (by linarith)]
        have h7 : ∑ j, (1 + tetrahedronMatrix.mulVec y j) / 2 = 2 := by
          rw [mulVec_apply, Fin.sum_univ_four]
          simp
          ring
        refine ⟨⟨fun j => ?_, ?_⟩, ?_⟩
        · rw [h6]
          have := abs_le.1 (h5 j)
          linarith
        · simp only [h6]
          exact h7.le
        · rw [← h7]
          refine Finset.sum_congr rfl fun j _ => ?_
          change a j * (a j * (1 + tetrahedronMatrix.mulVec y j) / 2) = _
          linear_combination (1 + tetrahedronMatrix.mulVec y j) / 2 * ha1 j
    · have h1 : ∀ j, (octahedronMap₂ a y j - octahedronMap₂ a w j) ^ 2 =
          (tetrahedronMatrix.mulVec y j - tetrahedronMatrix.mulVec w j) ^ 2 / 4 := fun j => by
        change (a j * (1 + tetrahedronMatrix.mulVec y j) / 2 -
          a j * (1 + tetrahedronMatrix.mulVec w j) / 2) ^ 2 = _
        linear_combination
          (tetrahedronMatrix.mulVec y j - tetrahedronMatrix.mulVec w j) ^ 2 / 4 * ha1 j
      simp only [h1]
      rw [mulVec_apply, mulVec_apply, Fin.sum_univ_four, Fin.sum_univ_three]
      simp
      ring

/-- **Every facet of the 24-cell is centrally symmetric.** -/
theorem isCentrallySymmetric_of_isFacet_twentyFourCell (hF : IsFacet twentyFourCell F) :
    IsCentrallySymmetric F := by
  obtain ⟨f, rfl, -⟩ := exists_octahedron_of_isFacet hF
  refine IsCentrallySymmetric.image ⟨0, isCenter_iff.2 fun y hy => ?_⟩ f
  rw [mem_crosspolytope] at hy ⊢
  simpa using hy

/-! ### The 24-cell is not a zonotope -/

/-- A triangle that is a face of the 24-cell: `x 0 = 1` and `x 1 + x 2 + x 3 = 1`. -/
theorem isFace_triangle_twentyFourCell :
    IsFace twentyFourCell {x ∈ twentyFourCell | x 0 = 1 ∧ x 1 + x 2 + x 3 = 1} := by
  have h1 : ∀ x ∈ twentyFourCell, x 0 ≤ 1 ∧ x 0 + x 1 + x 2 + x 3 ≤ 2 := fun x hx => by
    refine ⟨(le_abs_self _).trans (hx.1 0), le_trans ?_ hx.2⟩
    rw [Fin.sum_univ_four]
    linarith [le_abs_self (x 0), le_abs_self (x 1), le_abs_self (x 2), le_abs_self (x 3)]
  have h := isFace_setOf_eq_zero (P := twentyFourCell) (functionalSub
    ((2 : ℝ) • ContinuousLinearMap.proj 0 + ContinuousLinearMap.proj 1 +
      ContinuousLinearMap.proj 2 + ContinuousLinearMap.proj 3 : StrongDual ℝ (Fin 4 → ℝ)) 3)
      fun x hx => by
        have := h1 x hx
        simp only [functionalSub_apply, add_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        linarith
  convert h using 1
  ext x
  refine and_congr_right fun hx => ?_
  have := h1 x hx
  simp only [functionalSub_apply, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  constructor
  · rintro ⟨h2, h3⟩
    linarith
  · exact fun h => ⟨by linarith, by linarith⟩

/-- The triangle is not centrally symmetric. -/
theorem not_isCentrallySymmetric_triangle_twentyFourCell :
    ¬IsCentrallySymmetric {x ∈ twentyFourCell | x 0 = 1 ∧ x 1 + x 2 + x 3 = 1} := by
  rintro ⟨c, hc⟩
  rw [isCenter_iff] at hc
  have hnonneg : ∀ x ∈ {x ∈ twentyFourCell | x 0 = 1 ∧ x 1 + x 2 + x 3 = 1},
      0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 := by
    rintro x ⟨hx, h0, h1⟩
    have h2 := hx.2
    rw [Fin.sum_univ_four, h0, abs_one] at h2
    have := le_abs_self (x 1)
    have := le_abs_self (x 2)
    have := le_abs_self (x 3)
    refine ⟨?_, ?_, ?_⟩ <;> refine abs_eq_self.1 ?_ <;> linarith
  have hmem : ∀ σ ∈ twentyFourCellSigns, σ 0 = 1 → (σ 1 : ℝ) + σ 2 + σ 3 = 1 →
      (fun i => (σ i : ℝ)) ∈ {x ∈ twentyFourCell | x 0 = 1 ∧ x 1 + x 2 + x 3 = 1} :=
    fun σ hσ h0 h1 => ⟨mem_twentyFourCell_of_mem_signs hσ, by simp [h0], h1⟩
  have h1 := hc _ (hmem ![1, 1, 0, 0] (by decide +kernel) rfl (by simp))
  have h2 := hc _ (hmem ![1, 0, 1, 0] (by decide +kernel) rfl (by simp))
  have h3 := hc _ (hmem ![1, 0, 0, 1] (by decide +kernel) rfl (by simp))
  have h4 := (hnonneg _ h1).1
  have h5 := (hnonneg _ h2).2.1
  have h6 := (hnonneg _ h3).2.2
  have h7 := h1.2.2
  simp at h4 h5 h6 h7
  linarith

/-- **The 24-cell is not a zonotope**, although all its facets are centrally symmetric (G. M.
Ziegler, *Lectures on Polytopes*, p. 201). -/
theorem twentyFourCell_ne_zonotopeCell {ι : Type*} [Fintype ι] (v : ι → Fin 4 → ℝ)
    (z : Fin 4 → ℝ) : twentyFourCell ≠ zonotopeCell v z 0 := by
  intro h
  have hF := isFace_triangle_twentyFourCell
  have hne : {x ∈ twentyFourCell | x 0 = 1 ∧ x 1 + x 2 + x 3 = 1}.Nonempty :=
    ⟨fun i => ((![1, 1, 0, 0] : Fin 4 → SignType) i : ℝ),
      mem_twentyFourCell_of_mem_signs (by decide +kernel), by simp, by simp⟩
  rw [h] at hF hne
  obtain ⟨X, -, hX⟩ := (isFace_zonotope_iff hne).1 hF
  refine not_isCentrallySymmetric_triangle_twentyFourCell ?_
  rw [h, hX]
  exact ⟨_, isCenter_iff.2 fun x hx => by
    rw [← two_smul ℝ]
    exact sub_mem_zonotopeCell hx⟩

end Facets

end TopComb.Polytopes
