module

public import TauCeti.Topology.Homotopy.Extension.Ball
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Cubes, convex bodies, and the homotopy extension kit

The library's model of a ball is the sup-norm cube `[-1,1]^m = closedBall (0 : Fin m → ℝ) 1`
with boundary `sphere 0 1`. Products of cubes are cubes, and a cube is a PL ball.

The homotopy extension property is TauCeti's `TauCeti.HasHomotopyExtensionProperty` (at the pin).
This file adds what the globalization consumes:

* `TopComb.Cube`, `TopComb.CubeBd`, and `TopComb.hasHomotopyExtensionProperty_cubeBd`: the HEP of
  `([-1,1]^m, ∂[-1,1]^m)` (TauCeti's `hasHomotopyExtensionProperty_sphere_closedBall`);
* `TopComb.hasHomotopyExtensionProperty_of_isClosed_union` (**closed pasting**): if `X = A ∪ B` with
  `A`, `B` closed and `(B, A ∩ B)` has the HEP, then `(X, A)` has the HEP. With `σ^× = A ∪ N^×`,
  `A ∩ N^× = ∂N^×`, this gives the HEP of `(σ^×, σ^× − Int N^×)` from that of the cube pair
  `(N^×, ∂N^×)`;
* `TopComb.exists_homeomorph_closedBall_of_convex` and
  `TopComb.hasHomotopyExtensionProperty_frontier_of_convex`: a compact convex body `P` with nonempty
  interior in a finite-dimensional real normed space is homeomorphic to the closed unit ball, by a
  homeomorphism carrying `frontier P` onto the unit sphere (Mathlib's `exists_homeomorph_image_eq`),
  so `(P, frontier P)` has the HEP.

The boundary of the cylinder `∂(I × I^N)` is TauCeti's `hasHomotopyExtensionProperty_prodBoundary`.
-/

namespace TopComb

open Set Metric unitInterval TauCeti

/-- The standard cube `[-1,1]^m` (sup norm): the library's model of an `m`-ball. -/
abbrev Cube (m : ℕ) : Set (Fin m → ℝ) := closedBall 0 1

/-- The boundary `∂[-1,1]^m` (empty for `m = 0`). -/
abbrev CubeBd (m : ℕ) : Set (Fin m → ℝ) := sphere 0 1

theorem cubeBd_subset_cube (m : ℕ) : CubeBd m ⊆ Cube m := sphere_subset_closedBall

/-- **HEP of the cube pair** `([-1,1]^m, ∂[-1,1]^m)`. -/
theorem hasHomotopyExtensionProperty_cubeBd (m : ℕ) :
    HasHomotopyExtensionProperty (Subtype.val ⁻¹' CubeBd m : Set (Cube m)) :=
  hasHomotopyExtensionProperty_sphere_closedBall

/-- **Closed pasting.** If `X = A ∪ B` with `A` and `B` closed, and `A ∩ B` has the homotopy
extension property in `B`, then `A` has the homotopy extension property in `X`: extend over `B`
and paste with the given homotopy on `A`. -/
theorem hasHomotopyExtensionProperty_of_isClosed_union {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (h : HasHomotopyExtensionProperty (Subtype.val ⁻¹' A : Set B)) :
    HasHomotopyExtensionProperty A := by
  classical
  rw [hasHomotopyExtensionProperty_iff]
  intro Y _ f H hH
  have hmem : ∀ x : X, x ∉ A → x ∈ B := fun x hx =>
    ((hAB ▸ mem_univ x : x ∈ A ∪ B)).resolve_left hx
  obtain ⟨GB, hGB0, hGB1⟩ := hasHomotopyExtensionProperty_iff.1 h (f.restrict B)
    (H.comp ⟨fun q : I × (Subtype.val ⁻¹' A : Set B) => (q.1, (⟨q.2.1.1, q.2.2⟩ : A)),
      by fun_prop⟩) fun a => hH ⟨a.1.1, a.2⟩
  let G : I × X → Y := fun q =>
    if hq : q.2 ∈ A then H (q.1, ⟨q.2, hq⟩) else GB (q.1, ⟨q.2, hmem q.2 hq⟩)
  have hGA : ∀ (t : I) (x : X) (hx : x ∈ A), G (t, x) = H (t, ⟨x, hx⟩) := fun t x hx => by
    simp [G, hx]
  have hGB : ∀ (t : I) (x : X) (hx : x ∈ B), G (t, x) = GB (t, ⟨x, hx⟩) := fun t x hx => by
    by_cases hxA : x ∈ A
    · rw [hGA t x hxA]
      exact (hGB1 t ⟨⟨x, hx⟩, hxA⟩).symm
    · simp [G, hxA]
  have hcA : ContinuousOn G (univ ×ˢ A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (univ ×ˢ A).domRestrict G =
        H ∘ fun p : (univ ×ˢ A : Set (I × X)) => (p.1.1, (⟨p.1.2, p.2.2⟩ : A)) := by
      funext p
      exact hGA _ _ p.2.2
    rw [this]
    exact H.continuous.comp (by fun_prop)
  have hcB : ContinuousOn G (univ ×ˢ B) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (univ ×ˢ B).domRestrict G =
        GB ∘ fun p : (univ ×ˢ B : Set (I × X)) => (p.1.1, (⟨p.1.2, p.2.2⟩ : B)) := by
      funext p
      exact hGB _ _ p.2.2
    rw [this]
    exact GB.continuous.comp (by fun_prop)
  have hcont : Continuous G := by
    rw [← continuousOn_univ]
    have hu : (univ : Set (I × X)) = univ ×ˢ A ∪ univ ×ˢ B := by
      rw [← prod_union, hAB, univ_prod_univ]
    rw [hu]
    exact hcA.union_of_isClosed hcB (isClosed_univ.prod hA) (isClosed_univ.prod hB)
  refine ⟨⟨G, hcont⟩, fun x => ?_, fun t a => hGA t a a.2⟩
  by_cases hx : x ∈ A
  · exact (hGA 0 x hx).trans (hH ⟨x, hx⟩)
  · exact (hGB 0 x (hmem x hx)).trans (hGB0 ⟨x, hmem x hx⟩)

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A compact convex body is a ball**: if `P` is compact, convex, with nonempty interior, there
is a homeomorphism `P ≃ₜ closedBall 0 1` carrying `frontier P` onto the unit sphere. -/
theorem exists_homeomorph_closedBall_of_convex {P : Set E} (hc : Convex ℝ P) (hK : IsCompact P)
    (hint : (interior P).Nonempty) :
    ∃ h : P ≃ₜ closedBall (0 : E) 1,
      ∀ x : P, (x : E) ∈ frontier P ↔ ((h x : closedBall (0 : E) 1) : E) ∈ sphere (0 : E) 1 := by
  obtain ⟨e, -, hcl, hfr⟩ := exists_homeomorph_image_eq hc hint
    (NormedSpace.isVonNBounded_iff ℝ |>.2 hK.isBounded) (convex_closedBall (0 : E) 1)
    (by simp [interior_closedBall (0 : E) one_ne_zero])
    (NormedSpace.isVonNBounded_iff ℝ |>.2 isBounded_closedBall)
  rw [hK.isClosed.closure_eq, closure_closedBall] at hcl
  rw [frontier_closedBall (0 : E) one_ne_zero] at hfr
  refine ⟨(e.image P).trans (Homeomorph.setCongr hcl), fun x => ?_⟩
  change (x : E) ∈ frontier P ↔ e x ∈ sphere (0 : E) 1
  rw [← hfr]
  exact ⟨fun hx => mem_image_of_mem e hx, fun ⟨y, hy, hye⟩ => e.injective hye ▸ hy⟩

/-- **HEP of a convex body**: `(P, frontier P)` has the homotopy extension property for a compact
convex `P` with nonempty interior. -/
theorem hasHomotopyExtensionProperty_frontier_of_convex {P : Set E} (hc : Convex ℝ P)
    (hK : IsCompact P) (hint : (interior P).Nonempty) :
    HasHomotopyExtensionProperty (Subtype.val ⁻¹' frontier P : Set P) := by
  obtain ⟨h, hh⟩ := exists_homeomorph_closedBall_of_convex hc hK hint
  have hball := (hasHomotopyExtensionProperty_sphere_closedBall (E := E)).image_of_isClosed h.symm
    (isClosed_sphere.preimage continuous_subtype_val)
  convert hball using 1
  ext x
  simp only [mem_preimage, Homeomorph.image_symm, hh]

end Convex

end TopComb
