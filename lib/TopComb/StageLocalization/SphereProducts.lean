module

public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
public import TopComb.ClassifyingSpaces.CyclicPeriodicity.ScalarSpheres
public import TopComb.StageLocalization.SupportedClasses

/-!
# The cohomology of the product with an odd sphere in low degrees

* `TopComb.StageLocalization.eq_zero_of_sphere_prod`: if `H^n(Y; K) = 0` and `n ≤ 2N`, then
  `H^n(S(ℂ^{N+1}) × Y; K) = 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Topology TauCeti AlgebraicTopology Module

namespace TopComb.StageLocalization

variable (K : Type) [CommRing K] {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]

/-- For a space `S` homeomorphic to the sphere of dimension `m + 1` and `n ≤ m`, the group
`H^n(S × Y; K)` vanishes if `H^n(Y; K)` does. -/
theorem eq_zero_of_topSphere_prod {m n : ℕ} (e : S ≃ₜ TopCat.sphere.{0} (m + 1)) (hn : n ≤ m)
    (hY : ∀ a : CohomologyGroup K (TopCat.of Y) n, a = 0)
    (a : CohomologyGroup K (TopCat.of (S × Y)) n) : a = 0 := by
  let f : C(S × Y, TopCat.sphere.{0} (m + 1) × Y) :=
    ⟨Prod.map e id, e.continuous.prodMap continuous_id⟩
  let g : C(TopCat.sphere.{0} (m + 1) × Y, S × Y) :=
    ⟨Prod.map e.symm id, e.symm.continuous.prodMap continuous_id⟩
  have hgf : g.comp f = ContinuousMap.id _ :=
    ContinuousMap.ext fun x ↦ Prod.ext (e.symm_apply_apply x.1) rfl
  suffices h : pull g n a = 0 by
    rw [← pull_id n a, ← hgf, pull_comp, h, map_zero]
  obtain ⟨b, hb⟩ := (TopCat.mem_range_singularCohomologyMap_snd_iff (k := K)
    (M := ModuleCat.of K K) (TopCat.sphere.{0} (m + 1)) (TopCat.of Y) (n := n) (pull g n a)).2 (by
      intro p q hpq x hp
      obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
      have hz := isZero_singularHomologyFunctor_topCatSphere_of_ne (𝟙_ (ModuleCat.{0} K))
        (n := m + 1) (q := p) (by omega)
      have := ModuleCat.subsingleton_of_isZero hz
      rw [Subsingleton.elim x 0, map_zero]
      exact LinearMap.zero_apply _)
  rw [← hb, hY b, map_zero]
  rfl

/-- The sphere `S(ℂ^{N+1})` is homeomorphic to the sphere of dimension `2N + 1`. -/
def scalarSphereHomeomorph (N : ℕ) : ScalarSphere N ≃ₜ TopCat.sphere.{0} (2 * N + 1) :=
  (sphereHomeomorphOfFinrankEq (E := EuclideanSpace ℂ (Fin (N + 1)))
    (F := EuclideanSpace ℝ (Fin (2 * N + 1 + 1))) (by
      rw [finrank_real_of_complex, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      ring)).trans Homeomorph.ulift.symm

/-- **The product with an odd sphere.** If `H^n(Y; K) = 0` and `n ≤ 2N`, then
`H^n(S(ℂ^{N+1}) × Y; K) = 0`. -/
theorem eq_zero_of_sphere_prod {N n : ℕ} (hn : n ≤ 2 * N)
    (hY : ∀ a : CohomologyGroup K (TopCat.of Y) n, a = 0)
    (a : CohomologyGroup K (TopCat.of (ScalarSphere N × Y)) n) : a = 0 :=
  eq_zero_of_topSphere_prod K (scalarSphereHomeomorph N) hn hY a

end TopComb.StageLocalization
