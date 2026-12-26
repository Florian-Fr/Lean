module

public import TopComb.PseudosphereArrangements.Cuts
import DifferentialGeometry.Topology.Homeomorph.SphereExtension
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Dimensions of spheres and of their equators

* `IsTopSphere.dim_eq`: the dimension of a sphere is unique.
* `IsCut.isTopSphere_zeros`, `IsCut.zeros_eq_empty`: the zeros in a cut sphere of dimension `j + 1`
  form a sphere of dimension `j`, and there are no zeros in a cut sphere of dimension `0`.
* `equatorEmbedding`: the embedding of the sphere of dimension `j` as the equator of the sphere of
  dimension `j + 1`.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

variable {X : Type*} [TopologicalSpace X] {C : Set X} {i j : ℕ} {g : X → SignType}

/-- The dimension of a sphere is unique. -/
theorem IsTopSphere.dim_eq (h : IsTopSphere i C) (h' : IsTopSphere j C) : i = j := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  let f := DifferentialGeometry.Topology.sphereRadialHomeomorph (e.trans e'.symm)
  have h1 := Topology.IsOpenEmbedding.finrank_eq
    (E := EuclideanSpace ℝ (Fin (j + 1))) (F := EuclideanSpace ℝ (Fin (i + 1)))
    f.isOpenEmbedding (IsOpenEmbedding.id)
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h1
  omega

/-- The point `x` with an additional last coordinate `0`. -/
noncomputable def addZero (x : EuclideanSpace ℝ (Fin i)) : EuclideanSpace ℝ (Fin (i + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) x.ofLp 0)

/-- The point `x` without the last coordinate. -/
noncomputable def dropLast (x : EuclideanSpace ℝ (Fin (i + 1))) : EuclideanSpace ℝ (Fin i) :=
  WithLp.toLp 2 fun k => x k.castSucc

@[simp]
theorem addZero_last (x : EuclideanSpace ℝ (Fin i)) : addZero x (Fin.last i) = 0 := by
  simp [addZero]

@[simp]
theorem addZero_castSucc (x : EuclideanSpace ℝ (Fin i)) (k : Fin i) :
    addZero x k.castSucc = x k := by
  simp [addZero]

@[simp]
theorem dropLast_apply (x : EuclideanSpace ℝ (Fin (i + 1))) (k : Fin i) :
    dropLast x k = x k.castSucc := rfl

@[simp]
theorem dropLast_addZero (x : EuclideanSpace ℝ (Fin i)) : dropLast (addZero x) = x := by
  ext k
  simp

theorem addZero_dropLast {x : EuclideanSpace ℝ (Fin (i + 1))} (h : x (Fin.last i) = 0) :
    addZero (dropLast x) = x := by
  ext k
  induction k using Fin.lastCases with
  | last => simp [h]
  | cast k => simp

@[simp]
theorem norm_addZero (x : EuclideanSpace ℝ (Fin i)) : ‖addZero x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]

@[fun_prop]
theorem continuous_addZero : Continuous (addZero (i := i)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  induction k using Fin.lastCases with
  | last => simpa only [Fin.snoc_last] using continuous_const
  | cast k => simp only [Fin.snoc_castSucc]; fun_prop

@[fun_prop]
theorem continuous_dropLast : Continuous (dropLast (i := i)) := by
  unfold dropLast
  fun_prop

/-- The equator of the sphere of dimension `j + 1` is a sphere of dimension `j`. -/
noncomputable def equatorEmbedding (j : ℕ) :
    UnitSphere j ≃ₜ {x : UnitSphere (j + 1) | x.1 (Fin.last (j + 1)) = 0} where
  toFun x := ⟨⟨addZero x.1, by simp⟩, addZero_last _⟩
  invFun x := ⟨dropLast x.1.1, by
    rw [mem_sphere_zero_iff_norm, ← norm_addZero, addZero_dropLast x.2]
    exact mem_sphere_zero_iff_norm.1 x.1.2⟩
  left_inv x := Subtype.ext (dropLast_addZero _)
  right_inv x := Subtype.ext (Subtype.ext (addZero_dropLast x.2))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The zeros in a sphere of dimension `j + 1` that is cut form a sphere of dimension `j`. -/
theorem IsCut.isTopSphere_zeros (h : IsCut (j + 1) C g) : IsTopSphere j {x ∈ C | g x = 0} := by
  obtain ⟨f, hf⟩ := h
  have hf' : ∀ x, g (f x) = 0 ↔ x.1 (Fin.last (j + 1)) = 0 := fun x => by
    rw [hf, sign_eq_zero_iff]
  refine ⟨(equatorEmbedding j).trans
    { toFun := fun x => ⟨f x.1, (f x.1).2, (hf' _).2 x.2⟩
      invFun := fun x => ⟨f.symm ⟨x.1, x.2.1⟩, (hf' _).1 (by
        rw [f.apply_symm_apply]
        exact x.2.2)⟩
      left_inv := fun x => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩

/-- There are no zeros in a sphere of dimension `0` that is cut. -/
theorem IsCut.zeros_eq_empty (h : IsCut 0 C g) : {x ∈ C | g x = 0} = ∅ := by
  obtain ⟨f, hf⟩ := h
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h1 := hf (f.symm ⟨x, hx.1⟩)
  rw [f.apply_symm_apply] at h1
  replace h1 := sign_eq_zero_iff.1 (h1.symm.trans hx.2)
  have h2 := mem_sphere_zero_iff_norm.1 (f.symm ⟨x, hx.1⟩).2
  rw [EuclideanSpace.norm_eq] at h2
  simp only [Nat.reduceAdd, Fin.sum_univ_one] at h2
  have h3 : (f.symm ⟨x, hx.1⟩).1 (0 : Fin 1) = 0 := h1
  simp [h3] at h2

theorem IsTopSphere.isPreconnected (h : IsTopSphere (j + 1) C) : IsPreconnected C := by
  obtain ⟨e⟩ := h
  have h1 : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin (j + 1 + 1))) 1) :=
    isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
      norm_cast
      omega) 0 1
  have : PreconnectedSpace (UnitSphere (j + 1)) := isPreconnected_iff_preconnectedSpace.1 h1
  have h2 := isPreconnected_range (f := fun x => (e x : X)) (by fun_prop)
  convert h2
  exact (Subtype.range_coe.symm.trans (by rw [range_comp' Subtype.val e, e.surjective.range_eq,
    image_univ]))

end TopComb.PseudosphereArrangements
