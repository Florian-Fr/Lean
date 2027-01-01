module

public import TopComb.Dimension.Sphere
public import TopComb.Index.OrbitDegree.NormalModelExists
public import TopComb.Volovikov.SphereIndex

/-!
# Unit spheres of orthogonal representations

The unit sphere of an orthogonal representation `θ` of a group `G`, as a space with an action of
`G`.

* `TopComb.BoxCriterion.RepSphere`: the `G`-space;
* `TopComb.BoxCriterion.RepSphere.isENR`, `TopComb.BoxCriterion.RepSphere.isCohomologySphere`: the
  sphere is a Euclidean neighbourhood retract with the cohomology of a sphere.

These spheres are used for the criterion of arXiv:2610.32086, Theorem 3.6.
-/

@[expose] public section

noncomputable section

open Set Metric CategoryTheory Topology MulAction Module

namespace TopComb.BoxCriterion

variable {G : Type} [Group G] {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- The unit sphere of an orthogonal representation, as a `G`-space. -/
def RepSphere (_θ : G →* (T ≃ₗᵢ[ℝ] T)) : Type := sphere (0 : T) 1

namespace RepSphere

variable (θ : G →* (T ≃ₗᵢ[ℝ] T))

instance : TopologicalSpace (RepSphere θ) := inferInstanceAs (TopologicalSpace (sphere (0 : T) 1))

instance : T2Space (RepSphere θ) := inferInstanceAs (T2Space (sphere (0 : T) 1))

instance [FiniteDimensional ℝ T] : CompactSpace (RepSphere θ) :=
  inferInstanceAs (CompactSpace (sphere (0 : T) 1))

instance : MulAction G (RepSphere θ) := OrbitDegree.sphereAction θ

/-- The vector of a point of the sphere. -/
def val (x : RepSphere θ) : T := Subtype.val (p := (· ∈ sphere (0 : T) 1)) x

variable {θ}

theorem val_injective : Function.Injective (val θ) := Subtype.val_injective

theorem continuous_val : Continuous (val θ) := continuous_subtype_val

theorem norm_val (x : RepSphere θ) : ‖val θ x‖ = 1 := mem_sphere_zero_iff_norm.1 x.2

@[simp] theorem val_smul (g : G) (x : RepSphere θ) : val θ (g • x) = θ g (val θ x) := rfl

instance : ContinuousConstSMul G (RepSphere θ) :=
  ⟨fun g => Continuous.subtype_mk ((θ g).continuous.comp continuous_subtype_val) _⟩

/-- The point of the sphere given by a unit vector. -/
def mk (v : T) (hv : ‖v‖ = 1) : RepSphere θ := ⟨v, mem_sphere_zero_iff_norm.2 hv⟩

@[simp] theorem val_mk (v : T) (hv : ‖v‖ = 1) : val θ (mk v hv) = v := rfl

variable [FiniteDimensional ℝ T]

theorem isENR (h : 0 < finrank ℝ T) : IsENR (RepSphere θ) :=
  Or.inr (isEuclideanNeighborhoodRetract_sphere T h)

/-- The unit sphere has the cohomology of a sphere. -/
theorem isCohomologySphere (k : Type) [Field k] {n : ℕ} (h : finrank ℝ T = n + 1) :
    Volovikov.IsCohomologySphere k (RepSphere θ) n := by
  have h₁ (q : ℕ) := (TopCat.finrank_singularCohomology (k := k)
    (TopCat.of (sphere (0 : T) 1)) q).trans
      (ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ (ModuleCat.of k k) h q)
  have hk : finrank k (ModuleCat.of k k) = 1 := finrank_self k
  rw [hk] at h₁
  refine ⟨(h₁ 0).trans ?_, fun hn => (h₁ n).trans ?_, fun q h₀ hq => ?_⟩
  · rcases n with _ | n <;> simp
  · rw [ite_eq_left rfl, ite_eq_right hn.ne']
  · let e := (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) q).obj
      (ModuleCat.of k k)).mapIso (TopCat.isoOfHomeo (X := TopCat.of (sphere (0 : T) 1))
        (Y := TopCat.sphere n) ((TauCeti.sphereHomeomorphOfFinrankEq
          (h.trans (TauCeti.finrank_euclideanSpace_ulift_fin.{0} (n + 1)).symm)).trans
            (TauCeti.diskBoundaryHomeomorph (n + 1)).symm))).toLinearEquiv
    have hf := Module.Finite.equiv e.symm
    have h₂ := h₁ q
    rw [ite_eq_right hq, ite_eq_right h₀.ne'] at h₂
    have := (TopCat.finite_singularCohomology_iff (TopCat.of (sphere (0 : T) 1)) q).2 hf
    exact (Module.finrank_zero_iff (R := k) (M := (TopCat.of (sphere (0 : T) 1)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) q)).1 h₂

end RepSphere

end TopComb.BoxCriterion
