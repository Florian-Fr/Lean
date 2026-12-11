module

public import TopComb.Unknot.SimplexCollapse
public import TopComb.Unknot.PrismComplex

@[expose] public section

/-!
# A simplex collapses onto any of its points

`collapses_convexHull_point`: for an affinely independent `c : Fin (k+1) → E` and a point `x` of
its hull, `conv c ↘ {x}`.

This is used in the last step of Zeeman's Lemma 20 ("collapse the base onto the foot of the
arc").

**Proof.** Cone from `x`. For every nonempty `T ⊆ Fin (k+1)` that misses an index `i` with
`xᵢ > 0`, the hull of `x` and `c '' T` is a simplex. It collapses from its face `c '' T` onto the
facets through `x`. These cells are removed in order of decreasing `|T|`
(`collapses_iUnion_cells`).
* Two such cells meet only in kept parts. If `y = λx + μ` (`μ` supported on `T` and positive
  there) also equals `λ'x + μ'` (`μ'` supported on `T'`), then comparing barycentric coordinates
  at an index `i ∉ T` with `xᵢ > 0` gives `λ ≥ λ'`. At an index `j ∈ T \ T'` this gives
  `λ' xⱼ = λ xⱼ + μⱼ > λ' xⱼ`.
* The cells cover the simplex (radial decomposition `y = λx + μ` with `λ` maximal).
-/

noncomputable section

open Set Finset
open scoped Classical

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The kept part of the cone `conv (insert x S)` collapsed from its face `conv S`: the facets
through `x`. -/
def coneKept (x : E) (S : Finset E) : Set E :=
  ⋃ v ∈ S, convexHull ℝ (insert x (S.erase v) : Set E)

variable {m : ℕ} in
/-- The vertex family `x, p₀, …, p_m` of a cone. -/
def coneVerts (x : E) (p : Fin (m + 1) → E) : Fin (m + 2) → E := Fin.cons x p

variable {m : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem range_coneVerts (x : E) (p : Fin (m + 1) → E) :
    range (coneVerts x p) = insert x (range p) := by
  rw [coneVerts, Fin.range_cons]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem image_coneVerts_erase_succ (x : E) (p : Fin (m + 1) → E) (j : Fin (m + 1)) :
    coneVerts x p '' ↑(Finset.univ.erase j.succ) = insert x (p '' ↑(Finset.univ.erase j)) := by
  ext y
  simp only [Set.mem_image, Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
    Set.mem_singleton_iff, true_and, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i' => exact Or.inr ⟨i', fun h => hi (by rw [h]), rfl⟩
  · rintro (rfl | ⟨i', hi', rfl⟩)
    · exact ⟨0, (Fin.succ_ne_zero j).symm, rfl⟩
    · exact ⟨i'.succ, fun h => hi' (Fin.succ_injective _ h), rfl⟩

/-- `simplexKept` of a cone vertex family is the union of the facets through the apex. -/
theorem simplexKept_coneVerts (x : E) (p : Fin (m + 1) → E) :
    simplexKept (coneVerts x p) =
      ⋃ j, convexHull ℝ (insert x (p '' ((Finset.univ.erase j : Finset (Fin (m + 1))) : Set (Fin (m + 1))))) := by
  ext y
  simp only [simplexKept, mem_iUnion]
  constructor
  · rintro ⟨w, ⟨hw, i, hi0, hwi⟩, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi0
    refine ⟨j, ?_⟩
    rw [← image_coneVerts_erase_succ, convexHull_image_eq]
    refine ⟨w, ⟨hw, fun l hl => ?_⟩, rfl⟩
    have : l = j.succ := by
      by_contra h
      exact hl (Finset.mem_erase.2 ⟨h, Finset.mem_univ l⟩)
    rw [this, hwi]
  · rintro ⟨j, hj⟩
    rw [← image_coneVerts_erase_succ, convexHull_image_eq] at hj
    obtain ⟨w, ⟨hw, hwS⟩, rfl⟩ := hj
    exact ⟨w, ⟨hw, j.succ, Fin.succ_ne_zero j, hwS _ (Finset.notMem_erase _ _)⟩, rfl⟩

/-- **A cone collapses from its base face onto the facets through the apex.** If `insert x S`
is affinely independent, `x ∉ S` and `S` is nonempty, then `conv (insert x S)` is a collapse
cell with kept part `coneKept x S`. -/
theorem isCollapseCell_cone [FiniteDimensional ℝ E] {x : E} {S : Finset E} (hxS : x ∉ S)
    (hne : S.Nonempty) (hind : AffineIndependent ℝ ((↑) : ↥(insert x S) → E)) :
    IsCollapseCell (convexHull ℝ (insert x S : Set E)) (coneKept x S) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by have := hne.card_pos; omega⟩
  set p := enum hm
  have hrange : range (coneVerts x p) = (insert x S : Finset E) := by
    rw [range_coneVerts, range_enum hm, Finset.coe_insert]
  have hinj : Function.Injective (coneVerts x p) := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        exact absurd (hij ▸ enum_mem hm j : coneVerts x p 0 ∈ S) (by simpa [coneVerts] using hxS)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        exact absurd (hij.symm ▸ enum_mem hm i : coneVerts x p 0 ∈ S)
          (by simpa [coneVerts] using hxS)
      | succ j =>
        simp only [coneVerts, Fin.cons_succ] at hij
        rw [enum_injective hm hij]
  have hd : AffineIndependent ℝ (coneVerts x p) := by
    let e : Fin (m + 2) ≃ ↥(((insert x S : Finset E)) : Set E) :=
      (Equiv.ofInjective _ hinj).trans (Set.equivOfEq hrange)
    have : coneVerts x p = ((↑) : ↥(((insert x S : Finset E)) : Set E) → E) ∘ e := by
      funext i
      rfl
    rw [this]
    exact (affineIndependent_equiv e).2 hind
  have h := isCollapseCell_simplex hd
  rw [hrange, simplexKept_coneVerts] at h
  convert h using 1
  · rw [Finset.coe_insert]
  ext y
  simp only [coneKept, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨v, hv, hy⟩
    obtain ⟨j, rfl⟩ := exists_enum_eq hm hv
    refine ⟨j, ?_⟩
    rw [image_enum_erase hm j]
    exact hy
  · rintro ⟨j, hy⟩
    refine ⟨p j, enum_mem hm j, ?_⟩
    rw [image_enum_erase hm j] at hy
    exact hy

end TopComb
