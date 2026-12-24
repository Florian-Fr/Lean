module

public import TopComb.Cech.NerveMaps.SquaresOfClasses
import TopComb.Homotopy.MooreSpaces.FiniteModel

/-!
# Models of spheres with finite homotopy groups

* `TopComb.NerveMaps.nonempty_sphereModel`: for every `q ≥ 2` there is a model
  `TopComb.NerveMaps.SphereModel q` of the `q`-sphere, given by the mapping cones of two self-maps
  of `S^q` (`TopComb.MooreSpace.exists_finite_model`).
-/

@[expose] public section

noncomputable section

open Metric TopComb.MooreSpace

namespace TopComb.NerveMaps

/-- **Models of spheres.** For every `q ≥ 2` there are a simply connected space `Y` with finite
homotopy groups of order a power of `2`, a map `c : Y → Y'` and a sphere `S^q → Y'` such that every
composite `S^{2q-1} → Y → Y'` is homotopic to a map into `S^q`, the group `H^{2q}(Y'; ℤ/2)` is zero
and some class of `H^q(Y'; ℤ/2)` is detected by a map `S^q → Y`. -/
theorem nonempty_sphereModel {q : ℕ} (h : 2 ≤ q) : Nonempty (SphereModel q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨Y, Y', tY, tY', c, g, w, hY, hc, hf, h0, hw⟩ := exists_finite_model k
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have hn : k + 2 + (k + 2) = 2 * k + 2 + 1 + 1 := by omega
  exact ⟨{
    Y := Y
    Y' := Y'
    y := y
    card_homotopyGroup := fun i hi _ ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
      exact hc y j
    c := c
    j := c.comp g
    factor := by
      rw [hn]
      exact hf
    subsingleton := h0 (k + 2 + k) (by omega)
    w := w
    g := g
    map_ne_zero := hw }⟩

end TopComb.NerveMaps
