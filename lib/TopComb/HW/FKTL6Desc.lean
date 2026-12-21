module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Logic.Function.Basic

@[expose] public section

/-!
# Maps out of compact quotients (input of Weber's Lemma 6)

In the link step of Weber's disjoining move, homotopies
are built on a product cube
and descend to the join `Δ * A`, a quotient of the cube; the join coordinates of `Δ * B` are the
inverse of a map that is injective off the cone end. Both are continuous because a continuous map
from a compact set to a Hausdorff space is closed.

* `continuousOn_of_comp_image`: if `F ∘ κ` is continuous on a compact set `K`, then `F` is
  continuous on `κ(K)`.
* `continuousOn_invFunOn_image`: if `f` is continuous on a compact set `K`, injective on
  `K₀ ⊆ K`, and no point of `K ∖ K₀` has the same image as a point of `K₀`, the inverse of `f`
  on `K₀` is continuous on `f(K₀)`.
-/

open Set Function

namespace TopComb.HW

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Descent of continuity through a compact quotient**: if `F ∘ κ` is continuous on the compact
set `K` and `κ` is continuous on `K` with values in a Hausdorff space, then `F` is continuous on
`κ(K)`. -/
theorem continuousOn_of_comp_image [T2Space X] [T2Space Y] {K : Set X} (hK : IsCompact K)
    {κ : X → Y} (hκ : ContinuousOn κ K) {F : Y → Z} (hF : ContinuousOn (F ∘ κ) K) :
    ContinuousOn F (κ '' K) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  have hc : IsCompact (K ∩ (F ∘ κ) ⁻¹' C) :=
    hK.of_isClosed_subset (hF.preimage_isClosed_of_isClosed hK.isClosed hC) inter_subset_left
  refine ⟨κ '' (K ∩ (F ∘ κ) ⁻¹' C),
    (hc.image_of_continuousOn (hκ.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, -⟩
    exact ⟨hxC, x, hx, rfl⟩

/-- **The inverse of a map injective off a compact end is continuous**: if `f` is continuous on
the compact set `K`, injective on `K₀ ⊆ K`, and every point of `K` with the same image as a point
of `K₀` lies in `K₀`, then the inverse `invFunOn f K₀` is continuous on `f(K₀)`. -/
theorem continuousOn_invFunOn_image [Nonempty X] [T2Space Y] {K K₀ : Set X} (hK : IsCompact K)
    (hK₀ : K₀ ⊆ K) {f : X → Y} (hf : ContinuousOn f K) (hinj : InjOn f K₀)
    (hsep : ∀ x ∈ K, ∀ x₀ ∈ K₀, f x = f x₀ → x ∈ K₀) :
    ContinuousOn (invFunOn f K₀) (f '' K₀) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (K ∩ C), ((hK.inter_right hC).image_of_continuousOn
    (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hyim⟩
    have h1 := invFunOn_pos (f := f) (s := K₀) (b := y) (by
      obtain ⟨x, hx, rfl⟩ := hyim; exact ⟨x, hx, rfl⟩)
    exact ⟨⟨_, ⟨hK₀ h1.1, hy⟩, h1.2⟩, hyim⟩
  · rintro ⟨⟨x, ⟨hxK, hxC⟩, rfl⟩, hyim⟩
    refine ⟨?_, hyim⟩
    obtain ⟨x₀, hx₀, he⟩ := hyim
    have h1 := invFunOn_pos (f := f) (s := K₀) (b := f x) ⟨x₀, hx₀, he⟩
    have hx : x ∈ K₀ := hsep x hxK _ h1.1 h1.2.symm
    have : invFunOn f K₀ (f x) = x := hinj h1.1 hx h1.2
    simp only [mem_preimage, this]
    exact hxC

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The inverse on `K₀` is a right inverse on `f(K₀)` and a left inverse on `K₀`. -/
theorem invFunOn_image_spec [Nonempty X] {K₀ : Set X} {f : X → Y} {y : Y} (hy : y ∈ f '' K₀) :
    invFunOn f K₀ y ∈ K₀ ∧ f (invFunOn f K₀ y) = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact invFunOn_pos ⟨x, hx, rfl⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem invFunOn_apply_of_injOn [Nonempty X] {K₀ : Set X} {f : X → Y} (hinj : InjOn f K₀)
    {x : X} (hx : x ∈ K₀) : invFunOn f K₀ (f x) = x := by
  have h1 := invFunOn_pos (f := f) (s := K₀) (b := f x) ⟨x, hx, rfl⟩
  exact hinj h1.1 hx h1.2

end TopComb.HW
