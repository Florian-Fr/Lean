module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Layers of an array of vertices

The vertices of a simplex are arranged in the array `Fin m → Fin n`, that is `[n]^m`. A direction
`i` and a set `A ⊆ Fin n` determine the vertices `v` with `v i ∈ A`; they form the layers of `A` in
direction `i`. The face spanned by them is `layerFace i A`. The notation of the introduction of
arXiv:2412.16055 is `σ^{(i)}(A)`.

* `arraySimplex m n`: the simplex with vertex set `Fin m → Fin n`, in barycentric coordinates.
* `layerFace i A`: the face spanned by the layers of `A` in direction `i`.
* `HasLayerPartition f p`: for some direction `i` and some partition of `Fin n` into `p` nonempty
  parts, the images under `f` of the `p` faces spanned by the layers of the parts have a common
  point.
-/

@[expose] public section

open Function Set

namespace TopComb.ProductTverberg

variable {m n p : ℕ} {E : Type*}

/-- The simplex whose vertices are the elements of the array `Fin m → Fin n`: the nonnegative
vectors with sum `1`. -/
def arraySimplex (m n : ℕ) : Set ((Fin m → Fin n) → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1}

/-- The face of the simplex on the array `Fin m → Fin n` spanned by the vertices `v` with
`v i ∈ A`. It is denoted by `σ^{(i)}(A)` in arXiv:2412.16055. -/
def layerFace (i : Fin m) (A : Set (Fin n)) : Set ((Fin m → Fin n) → ℝ) :=
  {x | x ∈ arraySimplex m n ∧ ∀ v, x v ≠ 0 → v i ∈ A}

theorem layerFace_mono (i : Fin m) {A B : Set (Fin n)} (h : A ⊆ B) :
    layerFace i A ⊆ layerFace i B :=
  fun _ hx => ⟨hx.1, fun v hv => h (hx.2 v hv)⟩

theorem layerFace_subset (i : Fin m) (A : Set (Fin n)) :
    layerFace i A ⊆ arraySimplex m n :=
  fun _ hx => hx.1

/-- The face spanned by no layer is empty. -/
theorem nonempty_of_layerFace_nonempty {i : Fin m} {A : Set (Fin n)}
    (h : (layerFace i A).Nonempty) : A.Nonempty := by
  obtain ⟨x, hx, hA⟩ := h
  by_contra! h0
  have h1 : ∀ v, x v = 0 := fun v => by
    by_contra hv
    simpa [h0] using hA v hv
  have := hx.2
  simp [h1] at this

/-- For some direction `i` and some partition of `Fin n` into `p` nonempty parts, the images under
`f` of the faces spanned by the layers of the parts have a common point. The partition is given by a
map `c` onto `Fin p`, whose fibers are the parts. -/
def HasLayerPartition (f : ((Fin m → Fin n) → ℝ) → E) (p : ℕ) : Prop :=
  ∃ (i : Fin m) (c : Fin n → Fin p), Surjective c ∧
    (⋂ j, f '' layerFace i (c ⁻¹' {j})).Nonempty

/-- Pairwise disjoint sets of layers whose faces have images with a common point extend to a
partition. -/
theorem hasLayerPartition_of_disjoint {f : ((Fin m → Fin n) → ℝ) → E} (hp : 0 < p) (i : Fin m)
    {A : Fin p → Set (Fin n)} (hA : ∀ j k, j ≠ k → Disjoint (A j) (A k))
    (h : (⋂ j, f '' layerFace i (A j)).Nonempty) : HasLayerPartition f p := by
  classical
  obtain ⟨y, hy⟩ := h
  let c (w : Fin n) : Fin p := if h : ∃ j, w ∈ A j then h.choose else ⟨0, hp⟩
  have hc (j : Fin p) : A j ⊆ c ⁻¹' {j} := fun w hw => by
    have h : ∃ j, w ∈ A j := ⟨j, hw⟩
    have h1 : c w = h.choose := dite_eq_left h
    rw [mem_preimage, h1, mem_singleton_iff]
    by_contra hne
    exact disjoint_left.1 (hA _ _ hne) h.choose_spec hw
  refine ⟨i, c, fun j => ?_, y, mem_iInter.2 fun j =>
    image_mono (layerFace_mono i (hc j)) (mem_iInter.1 hy j)⟩
  obtain ⟨x, hx, -⟩ := mem_iInter.1 hy j
  obtain ⟨w, hw⟩ := nonempty_of_layerFace_nonempty ⟨x, hx⟩
  exact ⟨w, hc j hw⟩

end TopComb.ProductTverberg
