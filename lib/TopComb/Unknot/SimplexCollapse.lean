module

public import TopComb.Unknot.Prism

@[expose] public section

/-!
# Simplicial elementary collapses

A simplex `conv(c₀, …, c_{m+1})` collapses from its facet opposite `c₀` onto the union of the
facets through `c₀`. This is the move "collapse `bA` from `bB`" in Zeeman's proof of Lemma 20
(*Seminar on combinatorial topology*, Ch. IV).

It is a degenerate model prism: over the base simplex `Δ^m` with coordinates `x`, take bottom
`0` and top `x₀`. The map `(x, t) ↦ ∑ xᵢ Tᵢ + t (c₁ − c₀)`, with `T = (c₀, c₂, …, c_{m+1})`,
carries the model prism onto the simplex. In barycentric coordinates it is
`(x, t) ↦ (x₀ − t, t, x₁, …, x_m)`. The top `t = x₀` goes to the facet opposite `c₀`, the bottom
`t = 0` to the facet opposite `c₁`, and the walls `xᵢ = 0` (`i ≥ 1`) to the facets opposite
`c_{i+1}`.

## Main results

* `TopComb.simplexKept c`: the union of the facets through `c₀`, in barycentric coordinates.
* `TopComb.isCollapseCell_simplex`: for affinely independent `c`, `conv c` is a collapse cell with
  kept part `simplexKept c`.
-/

noncomputable section

open Set Finset

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- Barycentric coordinates `(x₀ − t, t, x₁, …, x_m)` of the image of `(x, t)`. -/
def simplexCoords (x : Fin (m + 1) → ℝ) (t : ℝ) : Fin (m + 2) → ℝ :=
  Fin.cons (x 0 - t) (Fin.cons t fun j : Fin m => x j.succ)

@[simp] theorem simplexCoords_zero (x : Fin (m + 1) → ℝ) (t : ℝ) :
    simplexCoords x t 0 = x 0 - t := rfl

@[simp] theorem simplexCoords_one (x : Fin (m + 1) → ℝ) (t : ℝ) :
    simplexCoords x t 1 = t := rfl

@[simp] theorem simplexCoords_succ_zero (x : Fin (m + 1) → ℝ) (t : ℝ) :
    simplexCoords x t (Fin.succ 0) = t := rfl

@[simp] theorem simplexCoords_succ_succ (x : Fin (m + 1) → ℝ) (t : ℝ) (j : Fin m) :
    simplexCoords x t j.succ.succ = x j.succ := rfl

theorem sum_simplexCoords (x : Fin (m + 1) → ℝ) (t : ℝ) :
    ∑ i, simplexCoords x t i = ∑ i, x i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (f := x)]
  simp only [simplexCoords, Fin.cons_zero, Fin.cons_succ]
  ring

/-- `simplexCoords` maps the model prism (bottom `0`, top `x₀`) onto the model simplex. -/
theorem simplexCoords_mem_modelSimplex_iff {x : Fin (m + 1) → ℝ} {t : ℝ} :
    simplexCoords x t ∈ modelSimplex (m + 1) ↔
      (x ∈ modelSimplex m ∧ 0 ≤ t ∧ t ≤ x 0) := by
  constructor
  · rintro ⟨h0, h1⟩
    have hx0 : 0 ≤ x 0 - t := h0 0
    have ht : 0 ≤ t := h0 1
    refine ⟨⟨fun i => ?_, by rwa [sum_simplexCoords] at h1⟩, ht, by linarith⟩
    cases i using Fin.cases with
    | zero => linarith
    | succ j => exact h0 j.succ.succ
  · rintro ⟨⟨hx0, hx1⟩, ht, htx⟩
    refine ⟨fun i => ?_, by rwa [sum_simplexCoords]⟩
    cases i using Fin.cases with
    | zero => simp only [simplexCoords_zero]; linarith
    | succ i =>
      cases i using Fin.cases with
      | zero => exact ht
      | succ j => exact hx0 j.succ

theorem simplexCoords_injective {x y : Fin (m + 1) → ℝ} {s t : ℝ}
    (h : simplexCoords x s = simplexCoords y t) : x = y ∧ s = t := by
  have h1 : s = t := congrFun h 1
  subst h1
  refine ⟨funext fun i => ?_, rfl⟩
  cases i using Fin.cases with
  | zero => have := congrFun h 0; simp only [simplexCoords_zero] at this; linarith
  | succ j => exact congrFun h j.succ.succ

/-- Every point of the model simplex is `simplexCoords x t` of a point of the prism. -/
theorem exists_simplexCoords_eq {w : Fin (m + 2) → ℝ} (hw : w ∈ modelSimplex (m + 1)) :
    ∃ x t, simplexCoords x t = w ∧ x ∈ modelSimplex m ∧ 0 ≤ t ∧ t ≤ x 0 := by
  refine ⟨Fin.cons (w 0 + w 1) fun j : Fin m => w j.succ.succ, w 1, ?_, ?_⟩
  · funext i
    cases i using Fin.cases with
    | zero => simp [simplexCoords]
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
  · have := simplexCoords_mem_modelSimplex_iff.1 (by
      have e : simplexCoords (Fin.cons (w 0 + w 1) fun j : Fin m => w j.succ.succ) (w 1) = w := by
        funext i
        cases i using Fin.cases with
        | zero => simp [simplexCoords]
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
      rwa [e])
    exact this

/-- The affine map realizing the simplex as a model prism. -/
def simplexPrismMap (c : Fin (m + 2) → E) : ((Fin (m + 1) → ℝ) × ℝ) →ᵃ[ℝ] E :=
  ((Fintype.linearCombination ℝ (Fin.cons (c 0) fun j : Fin m => c j.succ.succ)).comp
      (LinearMap.fst ℝ _ ℝ) +
    (LinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ).smulRight (c 1 - c 0)).toAffineMap

theorem simplexPrismMap_apply (c : Fin (m + 2) → E) (x : Fin (m + 1) → ℝ) (t : ℝ) :
    simplexPrismMap c (x, t) = simplexBaryMap c (simplexCoords x t) := by
  simp only [simplexPrismMap, LinearMap.coe_toAffineMap, LinearMap.add_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply, LinearMap.smulRight_apply,
    LinearMap.snd_apply, Fintype.linearCombination_apply, simplexBaryMap_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => simplexCoords x t i • c i),
    Fin.sum_univ_succ (f := fun i => simplexCoords x t i.succ • c i.succ)]
  simp only [Fin.cons_zero, Fin.cons_succ, simplexCoords_zero, simplexCoords_succ_zero,
    simplexCoords_succ_succ, smul_sub, sub_smul]
  rw [show (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) = 1 from rfl]
  abel

/-- The bottom `0` and top `x₀` of the model prism. -/
def simplexBottom : (Fin (m + 1) → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 0

/-- The top `x₀`. -/
def simplexTop : (Fin (m + 1) → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj (R := ℝ) 0).toAffineMap

theorem prismAdmissible_simplex : PrismAdmissible (simplexBottom (m := m)) simplexTop :=
  ⟨fun x hx => by simpa [simplexBottom, simplexTop] using hx.1 0,
    fun x _ hpos => by simpa [simplexBottom, simplexTop] using hpos 0⟩

/-- The kept part of a simplex collapsed from the facet opposite `c₀`: the facets through `c₀`. -/
def simplexKept (c : Fin (m + 2) → E) : Set E :=
  simplexBaryMap c '' {w ∈ modelSimplex (m + 1) | ∃ j ≠ 0, w j = 0}

theorem image_simplexPrismMap_prism (c : Fin (m + 2) → E) :
    simplexPrismMap c '' prism simplexBottom simplexTop = convexHull ℝ (range c) := by
  rw [← simplexBaryMap_image_modelSimplex]
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, h0, h1⟩, rfl⟩
    refine ⟨simplexCoords x t, simplexCoords_mem_modelSimplex_iff.2 ⟨hx, ?_, ?_⟩,
      (simplexPrismMap_apply c x t).symm⟩
    · simpa [simplexBottom] using h0
    · simpa [simplexTop] using h1
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, t, rfl, hx, ht, htx⟩ := exists_simplexCoords_eq hw
    exact ⟨(x, t), ⟨hx, by simpa [simplexBottom] using ht, by simpa [simplexTop] using htx⟩,
      simplexPrismMap_apply c x t⟩

theorem image_simplexPrismMap_prismKept (c : Fin (m + 2) → E) :
    simplexPrismMap c '' prismKept simplexBottom simplexTop = simplexKept c := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨⟨hx, h0, h1⟩, hk⟩, rfl⟩
    have h0' : 0 ≤ t := by simpa [simplexBottom] using h0
    have h1' : t ≤ x 0 := by simpa [simplexTop] using h1
    refine ⟨simplexCoords x t, ⟨simplexCoords_mem_modelSimplex_iff.2 ⟨hx, h0', h1'⟩, ?_⟩,
      (simplexPrismMap_apply c x t).symm⟩
    rcases hk with h | ⟨i, hi⟩
    · exact ⟨1, by simp, by simpa [simplexBottom] using h⟩
    · cases i using Fin.cases with
      | zero => exact ⟨1, by simp, by simp only [simplexCoords_one]; linarith⟩
      | succ j => exact ⟨j.succ.succ, by simp [Fin.succ_ne_zero], hi⟩
  · rintro ⟨w, ⟨hw, j, hj0, hj⟩, rfl⟩
    obtain ⟨x, t, rfl, hx, ht, htx⟩ := exists_simplexCoords_eq hw
    refine ⟨(x, t), ⟨⟨hx, by simpa [simplexBottom] using ht, by simpa [simplexTop] using htx⟩,
      ?_⟩, simplexPrismMap_apply c x t⟩
    cases j using Fin.cases with
    | zero => exact absurd rfl hj0
    | succ i =>
      cases i using Fin.cases with
      | zero => exact Or.inl (by simpa [simplexBottom] using hj)
      | succ l => exact Or.inr ⟨l.succ, hj⟩

/-- **A simplex collapses from a free facet.** For affinely independent `c`, `conv c` is a
collapse cell whose kept part is the union of the facets through `c₀`. -/
theorem isCollapseCell_simplex [FiniteDimensional ℝ E] {c : Fin (m + 2) → E}
    (hc : AffineIndependent ℝ c) : IsCollapseCell (convexHull ℝ (range c)) (simplexKept c) := by
  have h := isCollapseCell_image_prism (simplexPrismMap c) prismAdmissible_simplex ?_
  · rwa [image_simplexPrismMap_prism, image_simplexPrismMap_prismKept] at h
  · rintro ⟨x, s⟩ ⟨hx, hs0, hs1⟩ ⟨y, t⟩ ⟨hy, ht0, ht1⟩ hxy
    rw [simplexPrismMap_apply, simplexPrismMap_apply] at hxy
    have hmx := simplexCoords_mem_modelSimplex_iff.2
      ⟨hx, by simpa [simplexBottom] using hs0, by simpa [simplexTop] using hs1⟩
    have hmy := simplexCoords_mem_modelSimplex_iff.2
      ⟨hy, by simpa [simplexBottom] using ht0, by simpa [simplexTop] using ht1⟩
    obtain ⟨rfl, rfl⟩ := simplexCoords_injective (injOn_simplexBaryMap hc hmx hmy hxy)
    rfl

end TopComb
