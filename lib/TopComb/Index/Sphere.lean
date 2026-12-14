module

public import PaperLib.Combinatorics.Configuration.BorsukUlam
public import TopComb.BorsukUlam
public import TopComb.Index.Basic
public import TopComb.Index.Antipodal
public import Mathlib.Topology.TietzeExtension
public import TauCeti.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Borsuk–Ulam: the index of the sphere

The antipodal `d`-sphere has an equivariant map to itself, the inclusion into `ℝᵈ⁺¹`
(`indexLE_antipode`), and none to a lower-dimensional sphere (`sphere_obstruction`, from the
Borsuk–Ulam theorem of `TopComb/BorsukUlam.lean`), so its index is `d` (`index_sphere`).
`CoindexGE τ d`: an equivariant map from the antipodal `d`-sphere; it bounds the index from below
(`CoindexGE.le_index`) and is monotone in `d` (`CoindexGE.of_le`); every continuous map to
`ℝ^d` then agrees at some point and its image under `τ` (`CoindexGE.exists_eq`).
`CubeBoundary.radial`: the radial projection from the boundary of the cube, the domain of
PaperLib's theorem, to the Euclidean sphere.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`): `TopologicalFLM/Sphere.lean`
(general part).
-/

noncomputable section
open Set Topology
namespace TopComb

open Examples Metric
open scoped RealInnerProductSpace

/-- The boundary of the unit cube of `ℝⁿ⁺¹` (sup norm), the domain of PaperLib's Borsuk–Ulam
theorem. -/
abbrev CubeBoundary (n : ℕ) := {x : Fin (n+1) → ℝ // ‖x‖ = 1}

theorem CubeBoundary.toLp_ne_zero {n : ℕ} (x : CubeBoundary n) : WithLp.toLp 2 x.val ≠ 0 := by
  intro h
  have hh : x.val = 0 := congrArg WithLp.ofLp h
  simpa [hh] using x.property

/-- Radial projection of the cube boundary to the Euclidean sphere. -/
def CubeBoundary.radial (n : ℕ) : C(CubeBoundary n, Sphere n) := by
  let f : CubeBoundary n → EuclideanSpace ℝ (Fin (n+1)) := fun x => WithLp.toLp 2 x.val
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨fun x => ⟨NormedSpace.normalize (f x), ?_⟩, ?_⟩
  · simpa [f] using NormedSpace.norm_normalize (CubeBoundary.toLp_ne_zero x)
  · exact ((hf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (CubeBoundary.toLp_ne_zero x))).smul
      hf).subtype_mk _

/-- The inclusion `S^d ⊆ ℝᵈ⁺¹` is an equivariant map to the antipodal `d`-sphere. The proof
through the finite CW structure of `ℝPᵈ` is `Examples.sphere_via_quotient`. -/
theorem indexLE_antipode (d : ℕ) : IndexLE (antipode d) d :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, fun x => mem_sphere_zero_iff_norm.mp x.property,
    fun _ => rfl⟩

/-- **Borsuk–Ulam**: there is no equivariant map from the antipodal `d`-sphere to a
lower-dimensional sphere (`BorsukUlam.exists_zero_of_odd_euclidean`). -/
theorem sphere_obstruction {d k : ℕ} (h : IndexLE (antipode d) k) : d ≤ k := by
  by_contra! hk
  obtain ⟨u, hu, ho⟩ := h
  obtain ⟨x, hx⟩ := BorsukUlam.exists_zero_of_odd_euclidean hk u.continuous ho
  simpa [hx] using hu x

variable {X : Type*} [TopologicalSpace X]
/-- Coindex at least d, in its map-existence formulation. -/
def CoindexGE (τ : X → X) (d : ℕ) := ∃ f : C(Sphere d,X), ∀ x, f (-x) = τ (f x)

theorem CoindexGE.le_index {τ : X → X} {d : ℕ} (h : CoindexGE τ d) : ↑(d : ℝ) ≤ index τ := by
  classical
  obtain ⟨f,hf⟩ := h
  have hs : Nonempty (Sphere d) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  unfold index
  rw [ite_eq_left (hs.map f)]
  split_ifs with he
  · rw [WithTop.coe_le_coe, Nat.cast_le]
    exact sphere_obstruction ((Nat.find_spec he).pullback f hf)
  · exact le_top

/-- An odd map from a sphere restricts along every lower-dimensional equator. -/
theorem CoindexGE.of_le {τ : X → X} {d k : ℕ} (h : CoindexGE τ d) (hk : k ≤ d) :
    CoindexGE τ k := by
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

/-- **Borsuk–Ulam for a coindex bound.** If `CoindexGE τ d`, every continuous map `X → ℝ^d`
agrees at some point and its image under `τ`: apply `BorsukUlam.exists_antipodal_eq` to its
composite with an equivariant map from the antipodal `d`-sphere. -/
theorem CoindexGE.exists_eq {τ : X → X} {d : ℕ} (h : CoindexGE τ d) {f : X → Fin d → ℝ}
    (hf : Continuous f) : ∃ x, f x = f (τ x) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨x, hx⟩ := BorsukUlam.exists_antipodal_eq le_rfl (hf.comp g.continuous)
  exact ⟨g x, hx.trans (congrArg f (hg x))⟩

theorem index_sphere (d : ℕ) : index (antipode d) = ↑(d : ℝ) :=
  le_antisymm ((indexLE_antipode d).index_le le_rfl)
    (CoindexGE.le_index ⟨ContinuousMap.id _,fun _ => rfl⟩)

end TopComb
