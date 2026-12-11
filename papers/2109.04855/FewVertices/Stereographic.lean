module

public import FewVertices.Defs
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

/-! # Passing between Euclidean space and a punctured unit sphere -/

noncomputable section
namespace FewVertices

open TopComb Metric Set
open scoped RealInnerProductSpace

variable {N d : ℕ} {K : Cx N}

private def poleIsometry (p : sphere (0 : Point (d+1)) 1) :
    (ℝ ∙ (p : Point (d+1)))ᗮ ≃ₗᵢ[ℝ] Point d := by
  haveI : Fact (Module.finrank ℝ (Point (d+1)) = d+1) := ⟨by simp⟩
  have hp : (p : Point (d+1)) ≠ 0 := by
    intro h
    have hn : ‖(p : Point (d+1))‖ = 1 := by simp
    simp [h] at hn
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton d hp).repr

/-- An embedding of the realization into a sphere that avoids a point gives a Euclidean embedding. -/
theorem embedsIn_of_puncturedSphere (p : sphere (0 : Point (d+1)) 1)
    (g : K.space → sphere (0 : Point (d+1)) 1) (hc : Continuous g)
    (hi : Function.Injective g) (ha : ∀ x, g x ≠ p) : EmbedsIn K d := by
  classical
  have hp : ‖(p : Point (d+1))‖ = 1 := by simp
  let stereo := stereographic hp
  have hm : MapsTo g univ stereo.source := by
    intro x _
    change g x ∈ ({⟨p.val, by simp [hp]⟩}ᶜ : Set (sphere (0 : Point (d+1)) 1))
    simpa using ha x
  let u : K.space → Point d := fun x => poleIsometry p (stereo (g x))
  have huc : Continuous u := by
    exact continuousOn_univ.mp ((poleIsometry p).continuous.comp_continuousOn
      (stereo.continuousOn.comp hc.continuousOn hm))
  have hui : Function.Injective u := by
    intro x y h
    exact hi (stereo.injOn (hm (mem_univ x)) (hm (mem_univ y)) ((poleIsometry p).injective h))
  let f := fun x => if hx : x ∈ K.space then u ⟨x,hx⟩ else 0
  refine ⟨f, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · simpa [f, domRestrict_def] using huc
  · intro x hx y hy eq
    exact congrArg Subtype.val (hui (by simpa [f,hx,hy] using eq))

/-- Euclidean embeddings give embeddings into the one-point compactification sphere. -/
theorem EmbedsIn.embedsInSphere (h : EmbedsIn K d) : EmbedsInSphere K d := by
  obtain ⟨f,hc,hi⟩ := h
  let p : sphere (0 : Point (d+1)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hp : ‖(p : Point (d+1))‖ = 1 := by simp
  let e := (poleIsometry p).symm
  let g : Point d → sphere (0 : Point (d+1)) 1 := fun x => stereoInvFun hp (e x)
  have hgc : Continuous g := (continuous_stereoInvFun hp).comp e.continuous
  have hgi : Function.Injective g := by
    intro x y hxy
    apply e.injective
    have hh := congrArg (fun z : sphere (0 : Point (d+1)) 1 => stereoToFun p.val z) hxy
    simpa only [g, stereo_right_inv hp] using hh
  refine ⟨fun x => (g (f x)).val, (continuous_subtype_val.comp hgc).comp_continuousOn hc,
    fun x _ => (g (f x)).2, ?_⟩
  intro x hx y hy eq
  exact hi hx hy (hgi (Subtype.ext eq))

end FewVertices
