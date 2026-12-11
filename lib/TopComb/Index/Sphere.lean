module

public import PaperLib.Combinatorics.Configuration.BorsukUlam
public import TopComb.Index.Basic
public import TopComb.Index.Antipodal
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# Borsuk–Ulam: the index of the sphere

The antipodal `d`-sphere has no equivariant map to a lower-dimensional sphere (`sphere_obstruction`,
from PaperLib's Borsuk–Ulam theorem), so its index is `d` (`index_sphere`). `CoindexGE τ d`: an
equivariant map from the antipodal `d`-sphere; it bounds the index from below
(`CoindexGE.le_index`). `CubeBoundary.radial`: the radial projection from the boundary of the
cube, the domain of PaperLib's theorem, to the Euclidean sphere.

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

theorem sphere_obstruction {d k : ℕ} (h : IndexLE (antipode d) k) : d ≤ k := by
  by_contra! hk
  obtain ⟨u,hu,ho⟩ := h
  let F : C(CubeBoundary d, Fin d → ℝ) := ⟨fun x i =>
    if h : i.val < k+1 then u (CubeBoundary.radial d x) ⟨i.val,h⟩ else 0, by
      apply continuous_pi
      intro i
      split_ifs <;> fun_prop⟩
  obtain ⟨g,hg⟩ := F.exists_restrict_eq (isClosed_eq continuous_norm continuous_const)
  have eq (x : Fin (d+1) → ℝ) (hx : ‖x‖ = 1) : g x = F ⟨x,hx⟩ := DFunLike.congr_fun hg ⟨x,hx⟩
  obtain ⟨x,hx,hzero⟩ := PaperLib.Configuration.borsuk_ulam g.continuous (by
    intro x hx
    have hn : ‖-x‖ = 1 := by simpa using hx
    rw [eq _ hn, eq _ hx]
    have he : CubeBoundary.radial d ⟨-x,hn⟩ = antipode d (CubeBoundary.radial d ⟨x,hx⟩) :=
      Subtype.ext (NormedSpace.normalize_neg _)
    funext i
    simp only [F, ContinuousMap.coe_mk, Pi.neg_apply, he, ho]
    split_ifs <;> simp)
  rw [eq _ hx] at hzero
  have hu0 : u (CubeBoundary.radial d ⟨x,hx⟩) = 0 := by
    ext i
    have hh := congrFun hzero (⟨i.val, i.isLt.trans_le hk⟩ : Fin d)
    simpa [F, Nat.le_of_lt_succ i.isLt] using hh
  simpa [hu0] using hu (CubeBoundary.radial d ⟨x,hx⟩)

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

theorem index_sphere (d : ℕ) : index (antipode d) = ↑(d : ℝ) :=
  le_antisymm ((sphere_via_quotient d).index_le le_rfl)
    (CoindexGE.le_index ⟨ContinuousMap.id _,fun _ => rfl⟩)

end TopComb
