module

public import TopComb.CechBorel.ProjectiveCohomologyRing
public import TopComb.CechBorel.ProjectiveComponents

/-!
# Identities for pullbacks in Čech cohomology

The homomorphism `groupMap hf n : Ȟⁿ(Z; R) → Ȟⁿ(Y; R)` of a map `f : Y → Z`, for maps that are given
pointwise.

* `TopComb.Cech.groupMap_const`: constant maps induce zero in positive degrees.
* `TopComb.Cech.groupMap_congr`, `TopComb.Cech.groupMap_eq_self` and
  `TopComb.Cech.groupMap_groupMap`: equal maps, the identity and composites.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech

variable {R : Type} [CommRing R] {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Constant maps induce zero in positive degrees. -/
theorem groupMap_const (z : Z) {n : ℕ} (hn : n ≠ 0) (x : CohomologyGroup R Z n) :
    groupMap (continuous_const : Continuous fun _ : Y => z) n x = 0 := by
  have := subsingleton_cohomologyGroup_point.{0} R hn
  refine (groupMap_comp (f := fun _ : Y => PUnit.unit.{1}) continuous_const
    (g := fun _ : PUnit.{1} => z) continuous_const continuous_const x).trans ?_
  rw [Subsingleton.elim (groupMap _ n x) 0, map_zero]

/-- Maps that agree as functions induce the same map. -/
theorem groupMap_congr {f g : Y → Z} (hf : Continuous f) (hg : Continuous g) (h : ∀ y, f y = g y)
    {n : ℕ} (x : CohomologyGroup R Z n) : groupMap hf n x = groupMap hg n x := by
  obtain rfl : f = g := funext h
  rfl

/-- The composite of maps. -/
theorem groupMap_groupMap {W : Type} [TopologicalSpace W] {f : W → Y} (hf : Continuous f)
    {g : Y → Z} (hg : Continuous g) {l : W → Z} (hl : Continuous l) (h : ∀ y, g (f y) = l y)
    {n : ℕ} (x : CohomologyGroup R Z n) : groupMap hf n (groupMap hg n x) = groupMap hl n x := by
  obtain rfl : g ∘ f = l := funext h
  exact (groupMap_comp hf hg hl x).symm

/-- A map that agrees with the identity induces the identity. -/
theorem groupMap_eq_self {f : Y → Y} (hf : Continuous f) (h : ∀ y, f y = y) {n : ℕ}
    (x : CohomologyGroup R Y n) : groupMap hf n x = x :=
  (groupMap_congr hf continuous_id h x).trans (groupMap_id continuous_id x)

end TopComb.Cech
