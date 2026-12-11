module

public import TopComb.Cohomology.DoubleCover.FieldSheetPowers
public import TopComb.Cohomology.Powers
public import TopComb.Index.Sphere
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TopComb.Cohomology.DoubleCover.Naturality
public import TopComb.Cohomology.ModTwo.Basic
public import TopComb.Cohomology.ModTwo.CupPowers
public import TopComb.Cohomology.Projective.Real
public import TopComb.Cohomology.Singular
public import TopComb.Index.Antipodal

public section

/-!
# Detecting the characteristic class with real projective space

Restriction to a smaller antipodal sphere yields a projective-space
test map for the characteristic class of any principal double cover.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/ProjectiveDetection.lean`.
-/

noncomputable section
namespace TopComb
open Examples CategoryTheory TauCeti Topology

/-- An odd map from a sphere restricts along every lower-dimensional equator. -/
theorem CoindexGE.of_le {E : Type} [TopologicalSpace E] {τ : E → E} {d k : ℕ}
    (h : CoindexGE τ d) (hk : k ≤ d) : CoindexGE τ k := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin (k+1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d+1))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hk)
  have lands (x : Sphere k) : L x ∈ Metric.sphere 0 1 := by
    simpa only [mem_sphere_zero_iff_norm, LinearIsometry.norm_map] using x.property
  let ι : C(Sphere k,Sphere d) := ⟨fun x => ⟨L x, lands x⟩,
    (L.continuous.comp continuous_subtype_val).subtype_mk lands⟩
  refine ⟨f.comp ι, fun x => ?_⟩
  have hι : ι (-x) = -(ι x) := Subtype.ext (L.map_neg x)
  exact (congrArg f hι).trans (hf (ι x))

namespace Geometry
open Height.DoubleCover

theorem antipodal_principal (d : ℕ) : IsQuotientCoveringMap (projection d) ℤˣ :=
  RealProjectiveSpace.isQuotientCoveringMap_mk d

abbrev antipodalClass (d : ℕ) := w₁ (antipodal_principal d)

/-- The characteristic class of the antipodal cover, computed using F₂ chains,
has exactly the projective dimension as its mod-two cup height. -/
theorem antipodal_power_iff (d j : ℕ) : Height.power (antipodalClass d) j ≠ 0 ↔ j < d := by
  constructor
  · contrapose!
    intro hj
    have := RealProjectiveSpace.subsingleton_singularCohomology_of_lt (N := d) (k := Height.F)
      (.inl (by decide)) Height.R (show d < j+1 by omega)
    exact Subsingleton.elim _ _
  · intro hj
    have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (d+1))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, Nat.one_lt_cast]
      omega
    have : PathConnectedSpace (Sphere d) := isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere hr 0 zero_le_one)
    exact ModTwoCover.field_sheet_powers (antipodal_principal d)
      (sphere_vanishing d) j hj

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
    {p : C(E,B)} (hp : IsQuotientCoveringMap p ℤˣ)

include hp in
/-- Descent of an equivariant sphere map to the base of the double cover. -/
theorem projective_test_map {d : ℕ} (h : CoindexGE (fun x : E => (-1 : ℤˣ) • x) d) :
    ∃ (f : C(Sphere d,E)) (g : C(RP d,B)),
      (∀ x, p (f x) = g (projection d x)) ∧ (∀ x, f (-x) = (-1 : ℤˣ) • f x) := by
  obtain ⟨f,hf⟩ := h
  let q := (antipodal_principal d).toIsQuotientMap
  have constant : Function.FactorsThrough (p.comp f) (projection d) := by
    intro x y hxy
    rcases (projectiveDoubleCover d).fiber y x hxy with he | he
    · exact congrArg (p.comp f) he
    · change x = -y at he
      change p (f x) = p (f y)
      rw [he, hf, hp.map_smul]
  exact ⟨f, q.lift (p.comp f) constant, fun x => (DFunLike.congr_fun (q.lift_comp _ constant) x).symm, hf⟩

/-- The sheet class downstairs detects every positive power up to an odd sphere upstairs. -/
theorem cover_power_of_coindex {d j : ℕ} (h : CoindexGE (fun x : E => (-1 : ℤˣ) • x) d) (hj : j < d) :
    Height.power (w₁ hp) j ≠ 0 := by
  obtain ⟨f,g,comm,odd⟩ := projective_test_map hp h
  have pull := w₁_natural (antipodal_principal d) hp f g comm (fun x => by simpa using odd x)
  intro hz
  apply (antipodal_power_iff d j).2 hj
  change Postnikov.pull g Height.R 1 (w₁ hp) = antipodalClass d at pull
  rw [← pull, ← height_map, hz, map_zero]

end Geometry
end TopComb
